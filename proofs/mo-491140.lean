import OMAStatements.S_mo_491140
import Mathlib

open MeasureTheory Set Finset

namespace W3031

abbrev Pl := EuclideanSpace ℝ (Fin 2)

noncomputable def toPl (q : ℝ × ℝ) : Pl := !₂[q.1, q.2]

lemma toPl_apply0 (q : ℝ × ℝ) : toPl q 0 = q.1 := by simp [toPl]
lemma toPl_apply1 (q : ℝ × ℝ) : toPl q 1 = q.2 := by simp [toPl]

lemma toPl_cont : Continuous toPl := by
  unfold toPl
  fun_prop

lemma toPl_mp : MeasurePreserving toPl volume volume := by
  have h1 := (volume_preserving_finTwoArrow ℝ).symm
  have h2 := PiLp.volume_preserving_toLp (Fin 2)
  have h3 := h2.comp h1
  have hf : toPl = WithLp.toLp 2 ∘ ⇑MeasurableEquiv.finTwoArrow.symm := by
    funext q
    simp [toPl, MeasurableEquiv.finTwoArrow_symm_apply]
  rw [hf]
  exact h3

lemma vol_pl (S : Set Pl) (hS : MeasurableSet S) :
    volume S = ∫⁻ x, volume {y : ℝ | (!₂[x, y] : Pl) ∈ S} := by
  rw [← toPl_mp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (toPl_cont.measurable hS)]
  rfl

end W3031

namespace W3031

/-- linear interpolation along edge j -/
noncomputable def lin (a b : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  b j + (b (j+1) - b j) / (a (j+1) - a j) * (x - a j)

lemma lin_cont (a b : ℕ → ℝ) (j : ℕ) : Continuous (lin a b j) := by
  unfold lin; fun_prop

lemma integral_lin (a b : ℕ → ℝ) (j : ℕ) :
    ∫ x in a (j+1)..a j, lin a b j x = (a j - a (j+1)) * (b j + b (j+1)) / 2 := by
  unfold lin
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun x => x), integral_id]
  · rcases eq_or_ne (a (j+1)) (a j) with h | h
    · rw [h]; simp
    · have h' : a (j+1) - a j ≠ 0 := sub_ne_zero.mpr h
      field_simp
      ring
  · exact intervalIntegrable_const
  · exact (by fun_prop : Continuous fun x => (b (j+1) - b j) / (a (j+1) - a j) * (x - a j)).intervalIntegrable _ _

lemma seg_mem (a b : ℕ → ℝ) (j : ℕ) (x : ℝ) (_h1 : a (j+1) < x ∨ a j < x)
    (hx : (a (j+1) < x ∧ x ≤ a j) ∨ (a j < x ∧ x ≤ a (j+1))) :
    (!₂[x, lin a b j x] : Pl) ∈ segment ℝ (!₂[a j, b j] : Pl) (!₂[a (j+1), b (j+1)]) := by
  have hne : a (j+1) - a j ≠ 0 := by
    rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> intro h <;> linarith
  rw [segment_eq_image]
  refine ⟨(x - a j) / (a (j+1) - a j), ⟨?_, ?_⟩, ?_⟩
  · rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · apply div_nonneg_of_nonpos <;> linarith
    · apply div_nonneg <;> linarith
  · rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [div_le_one_of_neg (by linarith)]; linarith
    · rw [div_le_one (by linarith)]; linarith
  · ext i
    fin_cases i
    · simp; field_simp; ring
    · simp [lin]; field_simp; ring

lemma card_eq_aux (n : ℕ) (a : ℕ → ℝ) (han : a n = a 0) (x : ℝ) :
    ((range n).filter (fun j => a (j+1) < x ∧ x ≤ a j)).card =
    ((range n).filter (fun j => a j < x ∧ x ≤ a (j+1))).card := by
  have key : ∑ j ∈ range n, ((if x ≤ a j then (1:ℤ) else 0) - (if x ≤ a (j+1) then 1 else 0)) = 0 := by
    rw [Finset.sum_range_sub' (fun j => if x ≤ a j then (1:ℤ) else 0)]
    simp [han]
  have key2 : ∀ j, ((if x ≤ a j then (1:ℤ) else 0) - (if x ≤ a (j+1) then 1 else 0)) =
      (if a (j+1) < x ∧ x ≤ a j then 1 else 0) - (if a j < x ∧ x ≤ a (j+1) then 1 else 0) := by
    intro j
    simp only [← not_le]
    by_cases h1 : x ≤ a j <;> by_cases h2 : x ≤ a (j+1) <;> simp [h1, h2]
  simp_rw [key2, Finset.sum_sub_distrib, ← Finset.sum_filter] at key
  simp at key
  exact_mod_cast (sub_eq_zero.mp key)

theorem hull_ge (n : ℕ) (a b : ℕ → ℝ) (han : a n = a 0) (hbn : b n = b 0)
    (hcross : ∀ c, ∀ j < n, ∀ k < n, a (j+1) < c → c ≤ a j → a (k+1) < c → c ≤ a k → j = k)
    (H : Set Pl) (hHc : Convex ℝ H) (hHm : MeasurableSet H)
    (hseg : ∀ j < n, segment ℝ (!₂[a j, b j] : Pl) (!₂[a (j+1), b (j+1)]) ⊆ H) :
    ENNReal.ofReal ((1/2) * ∑ j ∈ range n, (a j * b (j+1) - a (j+1) * b j)) ≤ volume H := by
  set g : ℝ → ℝ := fun x => ∑ j ∈ range n, ((Ioc (a (j+1)) (a j)).indicator (lin a b j) x -
      (Ioc (a j) (a (j+1))).indicator (lin a b j) x) with hg
  have hint : ∀ j, Integrable (fun x => (Ioc (a (j+1)) (a j)).indicator (lin a b j) x -
      (Ioc (a j) (a (j+1))).indicator (lin a b j) x) := by
    intro j
    refine Integrable.sub ?_ ?_
    · exact (((lin_cont a b j).integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc
    · exact (((lin_cont a b j).integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc
  have gint : Integrable g := integrable_finsetSum _ (fun j _ => hint j)
  -- step 1: integral of g
  have step1 : ∫ x, g x = (1/2) * ∑ j ∈ range n, (a j * b (j+1) - a (j+1) * b j) := by
    rw [hg, integral_finsetSum _ (fun j _ => hint j)]
    have : ∀ j, ∫ x, ((Ioc (a (j+1)) (a j)).indicator (lin a b j) x -
        (Ioc (a j) (a (j+1))).indicator (lin a b j) x) = (a j - a (j+1)) * (b j + b (j+1)) / 2 := by
      intro j
      rw [← integral_lin a b j, integral_sub, integral_indicator measurableSet_Ioc,
        integral_indicator measurableSet_Ioc]
      · rfl
      · exact (((lin_cont a b j).integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
          measurableSet_Ioc
      · exact (((lin_cont a b j).integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
          measurableSet_Ioc
    simp_rw [this]
    have tel := Finset.sum_range_sub' (fun j => a j * b j) n
    simp only [han, hbn, sub_self] at tel
    have e : ∀ j, (a j - a (j+1)) * (b j + b (j+1)) / 2 =
        (1/2) * (a j * b (j+1) - a (j+1) * b j) + (1/2) * (a j * b j - a (j+1) * b (j+1)) := by
      intro j; ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, tel]
    ring
  -- step 2: pointwise bound
  have step2 : ∀ x, ENNReal.ofReal (g x) ≤ volume {y : ℝ | (!₂[x, y] : Pl) ∈ H} := by
    intro x
    set L := (range n).filter (fun j => a (j+1) < x ∧ x ≤ a j) with hL
    set Rr := (range n).filter (fun j => a j < x ∧ x ≤ a (j+1)) with hR
    have hcard : L.card = Rr.card := card_eq_aux n a han x
    have hL1 : L.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j hj k hk
      simp only [hL, Finset.mem_filter, Finset.mem_range] at hj hk
      exact hcross x j hj.1 k hk.1 hj.2.1 hj.2.2 hk.2.1 hk.2.2
    have gx : g x = ∑ j ∈ L, lin a b j x - ∑ j ∈ Rr, lin a b j x := by
      simp only [hg, Finset.sum_sub_distrib, hL, hR, Finset.sum_filter, indicator_apply, Set.mem_Ioc]
    have hconv : Convex ℝ {y : ℝ | (!₂[x, y] : Pl) ∈ H} := by
      intro y1 hy1 y2 hy2 s t hs ht hst
      have : (!₂[x, s • y1 + t • y2] : Pl) = s • (!₂[x, y1] : Pl) + t • (!₂[x, y2] : Pl) := by
        ext i; fin_cases i
        · simp; rw [← add_mul, hst, one_mul]
        · simp
      show (!₂[x, s • y1 + t • y2] : Pl) ∈ H
      rw [this]
      exact hHc hy1 hy2 hs ht hst
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL1 with h0 | h1
    · have hR0 : Rr.card = 0 := hcard ▸ h0
      rw [Finset.card_eq_zero] at h0 hR0
      rw [gx, h0, hR0]; simp
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (hcard ▸ h1)
      rw [gx, hj, hk, Finset.sum_singleton, Finset.sum_singleton]
      have hjm : j ∈ L := by rw [hj]; exact Finset.mem_singleton_self j
      have hkm : k ∈ Rr := by rw [hk]; exact Finset.mem_singleton_self k
      simp only [hL, hR, Finset.mem_filter, Finset.mem_range] at hjm hkm
      have m1 : lin a b j x ∈ {y : ℝ | (!₂[x, y] : Pl) ∈ H} :=
        hseg j hjm.1 (seg_mem a b j x (Or.inl hjm.2.1) (Or.inl hjm.2))
      have m2 : lin a b k x ∈ {y : ℝ | (!₂[x, y] : Pl) ∈ H} :=
        hseg k hkm.1 (seg_mem a b k x (Or.inr hkm.2.1) (Or.inr hkm.2))
      calc ENNReal.ofReal (lin a b j x - lin a b k x) = volume (Icc (lin a b k x) (lin a b j x)) := by
            rw [Real.volume_Icc]
        _ ≤ _ := measure_mono (hconv.ordConnected.out m2 m1)
  -- step 3
  have hgp : Integrable (fun x => max (g x) 0) := gint.pos_part
  calc ENNReal.ofReal ((1/2) * ∑ j ∈ range n, (a j * b (j+1) - a (j+1) * b j))
      = ENNReal.ofReal (∫ x, g x) := by rw [step1]
    _ ≤ ENNReal.ofReal (∫ x, max (g x) 0) := by
        apply ENNReal.ofReal_le_ofReal
        exact integral_mono gint hgp (fun x => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (g x) 0) := by
        rw [ofReal_integral_eq_lintegral_ofReal hgp (Filter.Eventually.of_forall (fun x => le_max_right _ _))]
    _ = ∫⁻ x, ENNReal.ofReal (g x) := by
        congr 1; funext x
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]; simp
    _ ≤ ∫⁻ x, volume {y : ℝ | (!₂[x, y] : Pl) ∈ H} := lintegral_mono step2
    _ = volume H := (vol_pl H hHm).symm

end W3031

namespace W3031
open Real

lemma cos_window (γ : ℝ) (hγ0 : 0 ≤ γ) (hγπ : γ ≤ π) (s : ℝ) (hs1 : γ - 2 * π < s)
    (hs2 : s ≤ γ) : cos γ ≤ cos s ↔ -γ ≤ s := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have ht1 : γ < -s := by linarith
    rcases le_or_gt (-s) π with hp | hp
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi hγ0 hp ht1
      rw [Real.cos_neg] at this; linarith
    · have e : cos s = cos (2 * π + s) := by
        rw [add_comm, Real.cos_add_two_pi]
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hγ0 (by linarith : 2 * π + s ≤ π) (by linarith)
      linarith
  · intro h
    rw [← Real.cos_abs s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) hγπ (abs_le.mpr ⟨by linarith, hs2⟩)

lemma cross_lemma (c' u w : ℝ) (huw : u < w) (hw : w ≤ u + 2 * π) (h1 : cos w < c')
    (h2 : c' ≤ cos u) : ∃ m : ℤ, u ≤ arccos c' + 2 * π * m ∧ arccos c' + 2 * π * m < w := by
  have hc1 : c' ≤ 1 := h2.trans (Real.cos_le_one u)
  have hc2 : -1 ≤ c' := (Real.neg_one_le_cos w).trans h1.le
  set γ := arccos c' with hγ
  have hγ0 : 0 ≤ γ := Real.arccos_nonneg c'
  have hγπ : γ ≤ π := Real.arccos_le_pi c'
  have hcγ : cos γ = c' := Real.cos_arccos hc2 hc1
  have hpi : 0 < π := Real.pi_pos
  set m : ℤ := ⌈(u - γ) / (2 * π)⌉ with hm
  have hm1 : (u - γ) / (2 * π) ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < (u - γ) / (2 * π) + 1 := Int.ceil_lt_add_one _
  have hz1 : u ≤ γ + 2 * π * m := by
    rw [div_le_iff₀ (by positivity)] at hm1; linarith
  have hz2 : γ + 2 * π * m < u + 2 * π := by
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at hm2
    linarith
  refine ⟨m, hz1, ?_⟩
  by_contra hcon
  push Not at hcon
  have eu : cos (u - m * (2 * π)) = cos u := Real.cos_sub_int_mul_two_pi u m
  have ew : cos (w - m * (2 * π)) = cos w := Real.cos_sub_int_mul_two_pi w m
  have hu' : -γ ≤ u - m * (2 * π) := by
    rw [← cos_window γ hγ0 hγπ _ (by linarith) (by linarith), eu, hcγ]; exact h2
  have hw' : cos γ ≤ cos (w - m * (2 * π)) := by
    rw [cos_window γ hγ0 hγπ _ (by linarith) (by linarith)]; linarith
  rw [ew, hcγ] at hw'
  linarith

theorem cross_cos (R : ℝ) (hR : 0 < R) (n : ℕ) (θ : ℕ → ℝ)
    (hmono : ∀ i j, i ≤ j → j ≤ n → θ i ≤ θ j) (hstep : ∀ j < n, θ j < θ (j+1))
    (hlen : θ n ≤ θ 0 + 2 * π) :
    ∀ c, ∀ j < n, ∀ k < n, R * cos (θ (j+1)) < c → c ≤ R * cos (θ j) →
      R * cos (θ (k+1)) < c → c ≤ R * cos (θ k) → j = k := by
  intro c j hj k hk h1 h2 h3 h4
  have g : ∀ i < n, R * cos (θ (i+1)) < c → c ≤ R * cos (θ i) →
      ∃ m : ℤ, θ i ≤ arccos (c / R) + 2 * π * m ∧ arccos (c / R) + 2 * π * m < θ (i+1) := by
    intro i hi e1 e2
    apply cross_lemma _ _ _ (hstep i hi)
    · have := hmono (i+1) n hi le_rfl
      have := hmono 0 i (Nat.zero_le _) hi.le
      linarith
    · rw [lt_div_iff₀ hR]; linarith
    · rw [div_le_iff₀ hR]; linarith
  obtain ⟨mj, hj1, hj2⟩ := g j hj h1 h2
  obtain ⟨mk, hk1, hk2⟩ := g k hk h3 h4
  by_contra hne
  have hpi : 0 < π := Real.pi_pos
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have a1 : θ (j+1) ≤ θ k := hmono _ _ hlt hk.le
    have a2 : θ (k+1) ≤ θ n := hmono _ _ hk le_rfl
    have a3 : θ 0 ≤ θ j := hmono _ _ (Nat.zero_le _) hj.le
    have b1 : (mj : ℝ) < mk := by nlinarith
    have b2 : (mk : ℝ) < mj + 1 := by nlinarith
    have c1 : mj < mk := by exact_mod_cast b1
    have c2 : mk < mj + 1 := by exact_mod_cast b2
    omega
  · have a1 : θ (k+1) ≤ θ j := hmono _ _ hlt hj.le
    have a2 : θ (j+1) ≤ θ n := hmono _ _ hj le_rfl
    have a3 : θ 0 ≤ θ k := hmono _ _ (Nat.zero_le _) hk.le
    have b1 : (mk : ℝ) < mj := by nlinarith
    have b2 : (mj : ℝ) < mk + 1 := by nlinarith
    have c1 : mk < mj := by exact_mod_cast b1
    have c2 : mj < mk + 1 := by exact_mod_cast b2
    omega

end W3031

namespace W3031
open Real

structure Nm (C : Set Pl) (R : ℝ) : Prop where
  pos : 0 < R
  cpt : IsCompact C
  cvx : Convex ℝ C
  memA : (!₂[-R, 0] : Pl) ∈ C
  memB : (!₂[R, 0] : Pl) ∈ C
  diam : ∀ p ∈ C, ∀ q ∈ C, dist p q ≤ 2 * R

lemma dist_pl (x1 y1 x2 y2 : ℝ) :
    dist (!₂[x1, y1] : Pl) (!₂[x2, y2]) = √((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

variable {C : Set Pl} {R : ℝ}

lemma Nm.sq_bounds (h : Nm C R) {x y : ℝ} (hp : (!₂[x, y] : Pl) ∈ C) :
    (x + R) ^ 2 + y ^ 2 ≤ 4 * R ^ 2 ∧ (x - R) ^ 2 + y ^ 2 ≤ 4 * R ^ 2 := by
  have hR := h.pos
  have d1 := h.diam _ hp _ h.memA
  have d2 := h.diam _ hp _ h.memB
  rw [dist_pl] at d1 d2
  have e1 := (Real.sqrt_le_iff.mp d1).2
  have e2 := (Real.sqrt_le_iff.mp d2).2
  constructor <;> nlinarith

lemma Nm.x_bounds (h : Nm C R) {x y : ℝ} (hp : (!₂[x, y] : Pl) ∈ C) : -R ≤ x ∧ x ≤ R := by
  have hR := h.pos
  obtain ⟨e1, e2⟩ := h.sq_bounds hp
  constructor <;> nlinarith

lemma Nm.y_sq (h : Nm C R) {x y : ℝ} (hp : (!₂[x, y] : Pl) ∈ C) :
    y ^ 2 ≤ 4 * R * (R - x) ∧ y ^ 2 ≤ 4 * R * (R + x) := by
  have hR := h.pos
  obtain ⟨e1, e2⟩ := h.sq_bounds hp
  obtain ⟨b1, b2⟩ := h.x_bounds hp
  constructor <;> nlinarith

lemma Nm.axis_mem (h : Nm C R) {x : ℝ} (hx : x ∈ Icc (-R) R) : (!₂[x, 0] : Pl) ∈ C := by
  have hR := h.pos
  have : (!₂[x, 0] : Pl) = ((R - x) / (2 * R)) • (!₂[-R, 0] : Pl) + ((R + x) / (2 * R)) • (!₂[R, 0] : Pl) := by
    ext i; fin_cases i
    · simp; field_simp; ring
    · simp
  rw [this]
  apply h.cvx h.memA h.memB
  · apply div_nonneg <;> linarith [hx.2]
  · apply div_nonneg <;> linarith [hx.1]
  · field_simp; ring

def fib (C : Set Pl) (x : ℝ) : Set ℝ := {y | (!₂[x, y] : Pl) ∈ C}

noncomputable def yp (C : Set Pl) (x : ℝ) : ℝ := sSup (fib C x)
noncomputable def ym (C : Set Pl) (x : ℝ) : ℝ := sInf (fib C x)

lemma Nm.fib_closed (h : Nm C R) (x : ℝ) : IsClosed (fib C x) := by
  have : fib C x = (fun y : ℝ => (!₂[x, y] : Pl)) ⁻¹' C := rfl
  rw [this]
  exact h.cpt.isClosed.preimage (by fun_prop)

lemma Nm.fib_bdd (h : Nm C R) (x : ℝ) : fib C x ⊆ Icc (-(2 * R)) (2 * R) := by
  intro y hy
  have hR := h.pos
  obtain ⟨e1, _⟩ := h.sq_bounds hy
  constructor <;> nlinarith

lemma Nm.fib_ne (h : Nm C R) {x : ℝ} (hx : x ∈ Icc (-R) R) : (0 : ℝ) ∈ fib C x := h.axis_mem hx

lemma Nm.fib_convex (h : Nm C R) (x : ℝ) : Convex ℝ (fib C x) := by
  intro y1 hy1 y2 hy2 s t hs ht hst
  have : (!₂[x, s • y1 + t • y2] : Pl) = s • (!₂[x, y1] : Pl) + t • (!₂[x, y2] : Pl) := by
    ext i; fin_cases i
    · simp; rw [← add_mul, hst, one_mul]
    · simp
  show (!₂[x, s • y1 + t • y2] : Pl) ∈ C
  rw [this]
  exact h.cvx hy1 hy2 hs ht hst

lemma Nm.yp_mem (h : Nm C R) {x : ℝ} (hx : x ∈ Icc (-R) R) : yp C x ∈ fib C x :=
  (h.fib_closed x).csSup_mem ⟨0, h.fib_ne hx⟩ ⟨2 * R, fun _ hy => (h.fib_bdd x hy).2⟩

lemma Nm.ym_mem (h : Nm C R) {x : ℝ} (hx : x ∈ Icc (-R) R) : ym C x ∈ fib C x :=
  (h.fib_closed x).csInf_mem ⟨0, h.fib_ne hx⟩ ⟨-(2 * R), fun _ hy => (h.fib_bdd x hy).1⟩

lemma Nm.le_yp (h : Nm C R) {x y : ℝ} (hy : y ∈ fib C x) : y ≤ yp C x :=
  le_csSup ⟨2 * R, fun _ hy => (h.fib_bdd x hy).2⟩ hy

lemma Nm.ym_le (h : Nm C R) {x y : ℝ} (hy : y ∈ fib C x) : ym C x ≤ y :=
  csInf_le ⟨-(2 * R), fun _ hy => (h.fib_bdd x hy).1⟩ hy

lemma Nm.mem_fib_iff (h : Nm C R) {x y : ℝ} (hx : x ∈ Icc (-R) R) :
    y ∈ fib C x ↔ ym C x ≤ y ∧ y ≤ yp C x := by
  constructor
  · intro hy; exact ⟨h.ym_le hy, h.le_yp hy⟩
  · intro hy
    exact (h.fib_convex x).ordConnected.out (h.ym_mem hx) (h.yp_mem hx) hy

lemma Nm.fib_empty (h : Nm C R) {x : ℝ} (hx : x ∉ Icc (-R) R) : fib C x = ∅ := by
  ext y; simp only [mem_empty_iff_false, iff_false]
  intro hy
  exact hx (h.x_bounds hy)

lemma Nm.yp_nonneg (h : Nm C R) {x : ℝ} (hx : x ∈ Icc (-R) R) : 0 ≤ yp C x := h.le_yp (h.fib_ne hx)
lemma Nm.ym_nonpos (h : Nm C R) {x : ℝ} (hx : x ∈ Icc (-R) R) : ym C x ≤ 0 := h.ym_le (h.fib_ne hx)

lemma Nm.yp_sq (h : Nm C R) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    (yp C x) ^ 2 ≤ 4 * R * (R - x) ∧ (yp C x) ^ 2 ≤ 4 * R * (R + x) := h.y_sq (h.yp_mem hx)
lemma Nm.ym_sq (h : Nm C R) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    (ym C x) ^ 2 ≤ 4 * R * (R - x) ∧ (ym C x) ^ 2 ≤ 4 * R * (R + x) := h.y_sq (h.ym_mem hx)

lemma Nm.yp_concave (h : Nm C R) : ConcaveOn ℝ (Icc (-R) R) (yp C) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x1 hx1 x2 hx2 s t hs ht hst
  apply h.le_yp
  have m1 := h.yp_mem hx1
  have m2 := h.yp_mem hx2
  have : (!₂[s • x1 + t • x2, s • yp C x1 + t • yp C x2] : Pl) =
      s • (!₂[x1, yp C x1] : Pl) + t • (!₂[x2, yp C x2] : Pl) := by
    ext i; fin_cases i <;> simp
  show (!₂[s • x1 + t • x2, s • yp C x1 + t • yp C x2] : Pl) ∈ C
  rw [this]
  exact h.cvx m1 m2 hs ht hst

lemma Nm.ym_convex (h : Nm C R) : ConvexOn ℝ (Icc (-R) R) (ym C) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x1 hx1 x2 hx2 s t hs ht hst
  apply h.ym_le
  have m1 := h.ym_mem hx1
  have m2 := h.ym_mem hx2
  have : (!₂[s • x1 + t • x2, s • ym C x1 + t • ym C x2] : Pl) =
      s • (!₂[x1, ym C x1] : Pl) + t • (!₂[x2, ym C x2] : Pl) := by
    ext i; fin_cases i <;> simp
  show (!₂[s • x1 + t • x2, s • ym C x1 + t • ym C x2] : Pl) ∈ C
  rw [this]
  exact h.cvx m1 m2 hs ht hst

/-- squeeze continuity at the endpoints -/
lemma endpoint_cont (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ)
    (hsq : ∀ x ∈ Icc (-R) R, f x ^ 2 ≤ 4 * R * (R - x) ∧ f x ^ 2 ≤ 4 * R * (R + x))
    (hint : ContinuousOn f (Ioo (-R) R)) : ContinuousOn f (Icc (-R) R) := by
  have hzR : f R = 0 := by
    have := (hsq R ⟨by linarith, le_rfl⟩).1
    simpa using this
  have hzL : f (-R) = 0 := by
    have := (hsq (-R) ⟨le_rfl, by linarith⟩).2
    simpa using this
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h1 | h1
  · -- x = -R
    subst h1
    rw [ContinuousWithinAt, hzL]
    have hlim : Filter.Tendsto (fun x => √(4 * R * (R + x))) (nhdsWithin (-R) (Icc (-R) R)) (nhds 0) := by
      have : Continuous (fun x => √(4 * R * (R + x))) := by fun_prop
      have h0 := this.continuousWithinAt (s := Icc (-R) R) (x := -R)
      simpa using h0.tendsto
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hsq y hy).2
  rcases eq_or_lt_of_le hx.2 with h2 | h2
  · subst h2
    rw [ContinuousWithinAt, hzR]
    have hlim2 : Filter.Tendsto (fun y => √(4 * x * (x - y))) (nhdsWithin x (Icc (-x) x)) (nhds 0) := by
      have : Continuous (fun y => √(4 * x * (x - y))) := by fun_prop
      have h0 := this.continuousWithinAt (s := Icc (-x) x) (x := x)
      simpa using h0.tendsto
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim2
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hsq y hy).1
  · exact (hint.continuousAt (Ioo_mem_nhds h1 h2)).continuousWithinAt

lemma Nm.yp_cont (h : Nm C R) : ContinuousOn (yp C) (Icc (-R) R) := by
  apply endpoint_cont R h.pos _ (fun x hx => h.yp_sq hx)
  have := h.yp_concave.continuousOn_interior
  rwa [interior_Icc] at this

lemma Nm.ym_cont (h : Nm C R) : ContinuousOn (ym C) (Icc (-R) R) := by
  apply endpoint_cont R h.pos _ (fun x hx => h.ym_sq hx)
  have := h.ym_convex.continuousOn_interior
  rwa [interior_Icc] at this

lemma Nm.yp_end (h : Nm C R) {x : ℝ} (hx : x = R ∨ x = -R) : yp C x = 0 ∧ ym C x = 0 := by
  have hR := h.pos
  have hxI : x ∈ Icc (-R) R := by rcases hx with rfl | rfl <;> constructor <;> linarith
  have a := h.yp_sq hxI
  have b := h.ym_sq hxI
  rcases hx with rfl | rfl
  · simp at a b
    exact ⟨a.1, b.1⟩
  · simp at a b
    exact ⟨a.2, b.2⟩

end W3031

namespace W3031
open Real

variable {C : Set Pl} {R : ℝ}

noncomputable def Y (C : Set Pl) (R t : ℝ) : ℝ := if 0 ≤ sin t then yp C (R * cos t) else ym C (R * cos t)

noncomputable def Pt (C : Set Pl) (R t : ℝ) : Pl := !₂[R * cos t, Y C R t]

lemma Nm.rcos_mem (h : Nm C R) (t : ℝ) : R * cos t ∈ Icc (-R) R := by
  have hR := h.pos
  constructor <;> nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t]

lemma Nm.sin_zero_end (h : Nm C R) {t : ℝ} (ht : sin t = 0) : R * cos t = R ∨ R * cos t = -R := by
  have := Real.sin_sq_add_cos_sq t
  rw [ht] at this
  have hc : cos t = 1 ∨ cos t = -1 := by
    have : (cos t - 1) * (cos t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  rcases hc with hc | hc <;> simp [hc]

lemma Nm.Y_cont (h : Nm C R) : Continuous (Y C R) := by
  unfold Y
  apply Continuous.if_le
  · exact h.yp_cont.comp_continuous (by fun_prop) (fun t => h.rcos_mem t)
  · exact h.ym_cont.comp_continuous (by fun_prop) (fun t => h.rcos_mem t)
  · fun_prop
  · fun_prop
  · intro t ht
    have e := h.yp_end (h.sin_zero_end ht.symm)
    rw [e.1, e.2]

lemma Y_periodic : Function.Periodic (Y C R) (2 * π) := by
  intro t
  simp [Y, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma Nm.Pt_mem (h : Nm C R) (t : ℝ) : Pt C R t ∈ C := by
  unfold Pt Y
  split_ifs
  · exact h.yp_mem (h.rcos_mem t)
  · exact h.ym_mem (h.rcos_mem t)

lemma Nm.vol_eq (h : Nm C R) : volume C = ENNReal.ofReal (∫ x in (-R)..R, (yp C x - ym C x)) := by
  have hR := h.pos
  rw [vol_pl C h.cpt.isClosed.measurableSet]
  have hfx : ∀ x, volume {y : ℝ | (!₂[x, y] : Pl) ∈ C} =
      (Icc (-R) R).indicator (fun x => ENNReal.ofReal (yp C x - ym C x)) x := by
    intro x
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
      have : {y : ℝ | (!₂[x, y] : Pl) ∈ C} = Icc (ym C x) (yp C x) := by
        ext y; exact h.mem_fib_iff hx
      rw [this, Real.volume_Icc]
    · rw [indicator_of_notMem hx]
      have : {y : ℝ | (!₂[x, y] : Pl) ∈ C} = ∅ := h.fib_empty hx
      rw [this, measure_empty]
  simp_rw [hfx]
  rw [lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal]
  · exact (h.yp_cont.sub h.ym_cont).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Pi.zero_apply]
    linarith [h.yp_nonneg hx, h.ym_nonpos hx]

lemma Nm.cov (h : Nm C R) :
    R * ∫ t in (0)..(2 * π), Y C R t * sin t = ∫ x in (-R)..R, (yp C x - ym C x) := by
  have hR := h.pos
  have hpi := Real.pi_pos
  have hd : ∀ x, HasDerivAt (fun t => R * cos t) (-(R * sin x)) x := by
    intro x
    have := (Real.hasDerivAt_cos x).const_mul R
    simpa using this
  have gen : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc (-R) R) → ∀ a b : ℝ,
      ∫ t in a..b, g (R * cos t) * (-(R * sin t)) = ∫ x in (R * cos a)..(R * cos b), g x := by
    intro g hg a b
    have := intervalIntegral.integral_comp_mul_deriv'' (f := fun t => R * cos t)
      (f' := fun t => -(R * sin t)) (g := g) (a := a) (b := b) (by fun_prop)
      (fun x _ => (hd x).hasDerivWithinAt) (by fun_prop)
      (hg.mono (by rintro _ ⟨t, _, rfl⟩; exact h.rcos_mem t))
    simpa using this
  have I1 : ∫ t in (0)..π, Y C R t * sin t = ∫ t in (0)..π, yp C (R * cos t) * sin t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hpi.le] at ht
    simp only [Y, if_pos (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]
  have I2 : ∫ t in π..(2 * π), Y C R t * sin t = ∫ t in π..(2 * π), ym C (R * cos t) * sin t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [Y]
    split_ifs with hs
    · have h0 : 0 ≤ sin (t - π) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2])
      rw [Real.sin_sub_pi] at h0
      have hs0 : sin t = 0 := le_antisymm (by linarith) hs
      have e := h.yp_end (h.sin_zero_end hs0)
      rw [e.1, e.2]
    · rfl
  have J1 := gen (yp C) h.yp_cont 0 π
  have J2 := gen (ym C) h.ym_cont π (2 * π)
  simp only [Real.cos_zero, Real.cos_pi, Real.cos_two_pi, mul_one, mul_neg_one] at J1 J2
  have K1 : ∫ t in (0)..π, yp C (R * cos t) * sin t = (1 / R) * ∫ x in (-R)..R, yp C x := by
    have e : ∫ t in (0)..π, yp C (R * cos t) * -(R * sin t) = -R * ∫ t in (0)..π, yp C (R * cos t) * sin t := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
    rw [e, intervalIntegral.integral_symm (-R) R] at J1
    field_simp
    linarith
  have K2 : ∫ t in π..(2 * π), ym C (R * cos t) * sin t = -(1 / R) * ∫ x in (-R)..R, ym C x := by
    have e : ∫ t in π..(2 * π), ym C (R * cos t) * -(R * sin t) = -R * ∫ t in π..(2 * π), ym C (R * cos t) * sin t := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
    rw [e] at J2
    field_simp
    linarith
  have hY : Continuous (fun t => Y C R t * sin t) := h.Y_cont.mul Real.continuous_sin
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hY.intervalIntegrable _ _)
    (hY.intervalIntegrable _ _), I1, I2, K1, K2, intervalIntegral.integral_sub
    (h.yp_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    (h.ym_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable]
  field_simp
  ring

end W3031

namespace W3031
open Real

variable {C : Set Pl} {R : ℝ}

noncomputable def th (n : ℕ) (t : ℝ) (j : ℕ) : ℝ := t + j * (2 * π / n)

noncomputable def shoe (C : Set Pl) (R : ℝ) (θ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1/2) * ∑ j ∈ range n, (R * cos (θ j) * Y C R (θ (j+1)) - R * cos (θ (j+1)) * Y C R (θ j))

lemma Nm.term_int (h : Nm C R) (α β : ℝ) :
    ∫ t in (0)..(2 * π), (R * cos (t + β) * Y C R (t + β + α) - R * cos (t + β + α) * Y C R (t + β))
      = 2 * sin α * (R * ∫ t in (0)..(2 * π), Y C R t * sin t) := by
  have hY := h.Y_cont
  set F : ℝ → ℝ := fun u => R * cos u * Y C R (u + α) - R * cos (u + α) * Y C R u with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hFp : Function.Periodic F (2 * π) := by
    intro u; simp only [hF]
    rw [show u + 2 * π + α = (u + α) + 2 * π by ring, Y_periodic, Y_periodic, Real.cos_add_two_pi,
      Real.cos_add_two_pi]
  have e1 : ∫ t in (0)..(2 * π), (R * cos (t + β) * Y C R (t + β + α) - R * cos (t + β + α) * Y C R (t + β))
      = ∫ t in (0)..(2 * π), F (t + β) := rfl
  rw [e1, intervalIntegral.integral_comp_add_right F β, zero_add, add_comm (2 * π) β,
    hFp.intervalIntegral_add_eq β 0, zero_add]
  set G : ℝ → ℝ := fun v => cos (v - α) * Y C R v with hG
  have hGc : Continuous G := by rw [hG]; fun_prop
  have hGp : Function.Periodic G (2 * π) := by
    intro u; simp only [hG]
    rw [Y_periodic, show u + 2 * π - α = (u - α) + 2 * π by ring, Real.cos_add_two_pi]
  have e2 : ∫ u in (0)..(2 * π), cos u * Y C R (u + α) = ∫ u in (0)..(2 * π), G u := by
    have : ∫ u in (0)..(2 * π), cos u * Y C R (u + α) = ∫ u in (0)..(2 * π), G (u + α) := by
      congr 1; funext u; simp [hG]
    rw [this, intervalIntegral.integral_comp_add_right G α, zero_add, add_comm (2 * π) α,
      hGp.intervalIntegral_add_eq α 0, zero_add]
  have i1 : IntervalIntegrable (fun u => R * (cos u * Y C R (u + α))) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun u => R * (cos u * Y C R (u + α))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => R * (cos (u + α) * Y C R u)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun u => R * (cos (u + α) * Y C R u)).intervalIntegrable _ _
  have i3 : IntervalIntegrable G volume 0 (2 * π) := hGc.intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun u => cos (u + α) * Y C R u) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun u => cos (u + α) * Y C R u).intervalIntegrable _ _
  have e3 : ∫ u in (0)..(2 * π), F u = R * (∫ u in (0)..(2 * π), cos u * Y C R (u + α))
      - R * (∫ u in (0)..(2 * π), cos (u + α) * Y C R u) := by
    have : ∫ u in (0)..(2 * π), F u = (∫ u in (0)..(2 * π), R * (cos u * Y C R (u + α)))
        - ∫ u in (0)..(2 * π), R * (cos (u + α) * Y C R u) := by
      rw [← intervalIntegral.integral_sub i1 i2]; congr 1; funext u; simp only [hF]; ring
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have e4 : (∫ u in (0)..(2 * π), G u) - ∫ u in (0)..(2 * π), cos (u + α) * Y C R u
      = 2 * sin α * ∫ t in (0)..(2 * π), Y C R t * sin t := by
    rw [← intervalIntegral.integral_sub i3 i4, ← intervalIntegral.integral_const_mul]
    congr 1; funext u; simp only [hG, Real.cos_sub, Real.cos_add]; ring
  rw [e3, e2]
  calc R * (∫ u in (0)..(2 * π), G u) - R * (∫ u in (0)..(2 * π), cos (u + α) * Y C R u)
      = R * ((∫ u in (0)..(2 * π), G u) - ∫ u in (0)..(2 * π), cos (u + α) * Y C R u) := by ring
    _ = _ := by rw [e4]; ring

lemma th_succ (n : ℕ) (t : ℝ) (j : ℕ) : th n t (j+1) = th n t j + 2 * π / n := by
  simp [th]; ring

lemma th_n (n : ℕ) (hn : n ≠ 0) (t : ℝ) : th n t n = t + 2 * π := by
  simp [th]; field_simp

lemma Nm.shoe_int (h : Nm C R) (n : ℕ) :
    ∫ t in (0)..(2 * π), shoe C R (th n t) n
      = n * sin (2 * π / n) * (R * ∫ t in (0)..(2 * π), Y C R t * sin t) := by
  have hY := h.Y_cont
  unfold shoe
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have : ∀ j ∈ range n, ∫ t in (0)..(2 * π), (R * cos (th n t j) * Y C R (th n t (j+1)) -
        R * cos (th n t (j+1)) * Y C R (th n t j)) =
        2 * sin (2 * π / n) * (R * ∫ t in (0)..(2 * π), Y C R t * sin t) := by
      intro j _
      rw [← h.term_int (2 * π / n) (j * (2 * π / n))]
      congr 1; funext t
      simp only [th_succ]; simp only [th]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · intro j _
    exact (by unfold th; fun_prop : Continuous fun t => (R * cos (th n t j) * Y C R (th n t (j+1)) -
        R * cos (th n t (j+1)) * Y C R (th n t j))).intervalIntegrable _ _

lemma Nm.shoe_cont (h : Nm C R) (n : ℕ) : Continuous (fun t => shoe C R (th n t) n) := by
  have hY := h.Y_cont
  unfold shoe th
  fun_prop

end W3031

namespace W3031
open Real

variable {C : Set Pl} {R : ℝ}

lemma Nm.vreal (h : Nm C R) : volume.real C = ∫ x in (-R)..R, (yp C x - ym C x) := by
  rw [measureReal_def, h.vol_eq, ENNReal.toReal_ofReal]
  apply intervalIntegral.integral_nonneg (by linarith [h.pos])
  intro x hx
  linarith [h.yp_nonneg hx, h.ym_nonpos hx]

lemma Nm.bdd (h : Nm C R) (n : ℕ) : BddAbove {a : ℝ | ∃ vertices : Fin n → Pl,
    (∀ i, vertices i ∈ C) ∧ a = volume.real (convexHull ℝ (Set.range vertices))} := by
  refine ⟨volume.real C, ?_⟩
  rintro a ⟨v, hv, rfl⟩
  apply measureReal_mono _ h.cpt.measure_lt_top.ne
  exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact hv i) h.cvx

lemma Nm.hull_le_max (h : Nm C R) (n : ℕ) (v : Fin n → Pl) (hv : ∀ i, v i ∈ C) :
    volume.real (convexHull ℝ (Set.range v)) ≤ OMA.S_mo_491140.maximalArea C n :=
  le_csSup (h.bdd n) ⟨v, hv, rfl⟩

lemma Nm.shoe_le_hull (h : Nm C R) (n : ℕ) (hn : 0 < n) (θ : ℕ → ℝ)
    (hmono : ∀ i j, i ≤ j → j ≤ n → θ i ≤ θ j) (hstep : ∀ j < n, θ j < θ (j+1))
    (hlen : θ n = θ 0 + 2 * π) :
    shoe C R θ n ≤ volume.real (convexHull ℝ (Set.range (fun i : Fin n => Pt C R (θ i)))) := by
  have hR := h.pos
  set v : Fin n → Pl := fun i => Pt C R (θ i) with hv
  set H := convexHull ℝ (Set.range v) with hH
  have hHc : IsCompact H := (Set.finite_range v).isCompact_convexHull ℝ
  have key := hull_ge n (fun j => R * cos (θ j)) (fun j => Y C R (θ j))
    (by simp only [hlen, Real.cos_add_two_pi]) (by simp only [hlen]; exact Y_periodic _)
    (cross_cos R hR n θ hmono hstep hlen.le) H (convex_convexHull ℝ _)
    hHc.isClosed.measurableSet ?_
  · rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hHc.measure_lt_top.ne).mp key
  · intro j hj
    apply segment_subset_convexHull
    · exact ⟨⟨j, hj⟩, rfl⟩
    · rcases Nat.lt_or_ge (j+1) n with h1 | h1
      · exact ⟨⟨j+1, h1⟩, rfl⟩
      · have : j + 1 = n := by omega
        refine ⟨⟨0, hn⟩, ?_⟩
        simp only [hv, Pt, this, hlen, Real.cos_add_two_pi]
        rw [Y_periodic]

lemma Nm.ineq (h : Nm C R) (n : ℕ) (hn : 3 ≤ n) :
    n * sin (2 * π / n) * volume.real C ≤ 2 * π * OMA.S_mo_491140.maximalArea C n := by
  have hpi := Real.pi_pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα : 0 < 2 * π / n := by positivity
  have hle : ∀ t, shoe C R (th n t) n ≤ OMA.S_mo_491140.maximalArea C n := by
    intro t
    refine (h.shoe_le_hull n (by omega) (th n t) ?_ ?_ (by rw [th_n n (by omega)]; simp [th])).trans
      (h.hull_le_max n _ (fun i => h.Pt_mem _))
    · intro i j hij _
      simp only [th]
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      nlinarith
    · intro j _
      rw [th_succ]; linarith
  have hint : ∫ t in (0)..(2 * π), shoe C R (th n t) n ≤
      ∫ t in (0)..(2 * π), OMA.S_mo_491140.maximalArea C n :=
    intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 2 * π)
      ((h.shoe_cont n).intervalIntegrable _ _) intervalIntegrable_const (fun t _ => hle t)
  rw [h.shoe_int n, h.cov, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  rw [h.vreal]
  linarith

end W3031

namespace W3031
open Real

variable {C : Set Pl} {R : ℝ}

lemma th_mono (n : ℕ) (t : ℝ) : ∀ i j, i ≤ j → j ≤ n → th n t i ≤ th n t j := by
  intro i j hij _
  simp only [th]
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : 0 ≤ 2 * π / n := by have := Real.pi_pos; positivity
  nlinarith

lemma Nm.shoe_le_M (h : Nm C R) (n : ℕ) (hn : 3 ≤ n) (t : ℝ) :
    shoe C R (th n t) n ≤ OMA.S_mo_491140.maximalArea C n := by
  have hpi := Real.pi_pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα : 0 < 2 * π / n := by positivity
  refine (h.shoe_le_hull n (by omega) (th n t) (th_mono n t) ?_ (by rw [th_n n (by omega)]; simp [th])).trans
    (h.hull_le_max n _ (fun i => h.Pt_mem _))
  intro j _
  rw [th_succ]; linarith

lemma shoe_periodic (n : ℕ) (t : ℝ) : shoe C R (th n (t + 2 * π)) n = shoe C R (th n t) n := by
  unfold shoe
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have e : ∀ j, th n (t + 2 * π) j = th n t j + 2 * π := by intro j; simp [th]; ring
  rw [e, e, Real.cos_add_two_pi, Real.cos_add_two_pi, Y_periodic, Y_periodic]

/-- In the equality case every rotated sample polygon is optimal. -/
lemma Nm.shoe_eq (h : Nm C R) (n : ℕ) (hn : 3 ≤ n)
    (heq : 2 * π * OMA.S_mo_491140.maximalArea C n ≤ n * sin (2 * π / n) * volume.real C) (t : ℝ) :
    shoe C R (th n t) n = OMA.S_mo_491140.maximalArea C n := by
  have hpi := Real.pi_pos
  set M := OMA.S_mo_491140.maximalArea C n
  apply le_antisymm (h.shoe_le_M n hn t)
  by_contra hlt
  push Not at hlt
  have hc := h.shoe_cont n
  have hper : Function.Periodic (fun s => shoe C R (th n s) n) (2 * π) := fun s => shoe_periodic n s
  have h1 : ∫ s in (t - π)..(t - π + 2 * π), shoe C R (th n s) n < ∫ s in (t - π)..(t - π + 2 * π), M := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
      hc.continuousOn continuousOn_const
    · intro s _; exact h.shoe_le_M n hn s
    · exact ⟨t, ⟨by linarith, by linarith⟩, hlt⟩
  rw [hper.intervalIntegral_add_eq (t - π) 0, zero_add, h.shoe_int n, h.cov, ← h.vreal,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  have : t - π + 2 * π - (t - π) = 2 * π := by ring
  rw [this] at h1
  linarith

/-- the basic local optimality inequality -/
lemma Nm.local_opt (h : Nm C R) (n : ℕ) (hn : 3 ≤ n)
    (heq : 2 * π * OMA.S_mo_491140.maximalArea C n ≤ n * sin (2 * π / n) * volume.real C)
    (t s : ℝ) (hs1 : t - 2 * π / n < s) (hs2 : s < t + 2 * π / n) :
    2 * sin (2 * π / n) * sin t * (Y C R s - Y C R t) ≤
      (Y C R (t + 2 * π / n) - Y C R (t - 2 * π / n)) * (cos t - cos s) := by
  have hR := h.pos
  have hpi := Real.pi_pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set α := 2 * π / n with hα
  have hα0 : 0 < α := by positivity
  set θ : ℕ → ℝ := fun j => if j = 0 then s else if j = n then s + 2 * π else th n t j with hθ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hθ0 : θ 0 = s := by simp [hθ]
  have hθn : θ (m+2) = s + 2 * π := by simp [hθ]
  have hθj : ∀ j, 1 ≤ j → j ≤ m + 1 → θ j = th (m+2) t j := by
    intro j h1 h2; simp only [hθ]; rw [if_neg (by omega), if_neg (by omega)]
  have hthn : th (m+2) t (m+1) = t - α + 2 * π := by
    simp only [th, hα]; push_cast; field_simp; ring
  have hth1 : th (m+2) t 1 = t + α := by simp [th, hα]
  -- monotonicity of θ
  have hmono : ∀ i j, i ≤ j → j ≤ m + 2 → θ i ≤ θ j := by
    intro i j hij hj
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      rw [hθ0]
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0; rw [hθ0]
      rcases eq_or_lt_of_le hj with hj2 | hj2
      · rw [hj2, hθn]; linarith
      · rw [hθj j hj0 (by omega)]
        have := th_mono (m+2) t 1 j hj0 (by omega)
        linarith
    · rcases eq_or_lt_of_le hj with hj2 | hj2
      · rw [hj2, hθn]
        rcases eq_or_lt_of_le (show i ≤ m + 2 by omega) with hi2 | hi2
        · rw [hi2, hθn]
        · rw [hθj i hi (by omega)]
          have := th_mono (m+2) t i (m+1) (by omega) (by omega)
          linarith
      · rw [hθj i hi (by omega), hθj j (by omega) (by omega)]
        exact th_mono (m+2) t i j hij (by omega)
  have hstep : ∀ j < m + 2, θ j < θ (j+1) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0; rw [hθ0, hθj 1 le_rfl (by omega), hth1]; linarith
    rcases eq_or_lt_of_le (show j ≤ m + 1 by omega) with hj1 | hj1
    · rw [hj1, hθn, hθj (m+1) (by omega) le_rfl, hthn]; linarith
    · rw [hθj j hj0 (by omega), hθj (j+1) (by omega) (by omega), th_succ]; linarith
  have hle : shoe C R θ (m+2) ≤ OMA.S_mo_491140.maximalArea C (m+2) :=
    (h.shoe_le_hull (m+2) (by omega) θ hmono hstep hθn).trans
      (h.hull_le_max (m+2) _ (fun i => h.Pt_mem _))
  rw [← h.shoe_eq (m+2) hn heq t] at hle
  -- compare the two shoelace sums
  unfold shoe at hle
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ (n := m + 1),
    Finset.sum_range_succ' (n := m)] at hle
  have hmid : ∑ j ∈ range m, (R * cos (θ (j + 1)) * Y C R (θ (j + 1 + 1)) -
      R * cos (θ (j + 1 + 1)) * Y C R (θ (j + 1))) =
      ∑ j ∈ range m, (R * cos (th (m+2) t (j + 1)) * Y C R (th (m+2) t (j + 1 + 1)) -
      R * cos (th (m+2) t (j + 1 + 1)) * Y C R (th (m+2) t (j + 1))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hθj (j+1) (by omega) (by omega), hθj (j+1+1) (by omega) (by omega)]
  rw [hmid] at hle
  rw [hθ0, hθn, hθj 1 le_rfl (by omega), hθj (m+1) (by omega) le_rfl, hth1, hthn] at hle
  have e0 : th (m+2) t 0 = t := by simp [th]
  have e2 : th (m+2) t (m+1+1) = t + 2 * π := by rw [th_n (m+2) (by omega)]
  rw [e0, e2] at hle
  have hYp : ∀ x, Y C R (x + 2 * π) = Y C R x := fun x => Y_periodic x
  simp only [Real.cos_add_two_pi, hYp] at hle
  have e3 : cos (t + α) - cos (t - α) = -2 * sin t * sin α := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have key : R * ((cos s - cos t) * (Y C R (t + α) - Y C R (t - α)) -
      (Y C R s - Y C R t) * (cos (t + α) - cos (t - α))) ≤ 0 := by
    nlinarith [hle]
  rw [e3] at key
  have key2 : (cos s - cos t) * (Y C R (t + α) - Y C R (t - α)) -
      (Y C R s - Y C R t) * (-2 * sin t * sin α) ≤ 0 := by
    by_contra hc; push Not at hc
    have := mul_pos hR hc
    linarith
  nlinarith [key2]

end W3031

namespace W3031
open Real Asymptotics Filter Topology

variable {C : Set Pl} {R : ℝ}

lemma sin_alpha_pos (n : ℕ) (hn : 3 ≤ n) : 0 < sin (2 * π / n) := by
  have hpi := Real.pi_pos
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

lemma Nm.Y_deriv (h : Nm C R) (n : ℕ) (hn : 3 ≤ n)
    (heq : 2 * π * OMA.S_mo_491140.maximalArea C n ≤ n * sin (2 * π / n) * volume.real C)
    (t : ℝ) (ht : sin t ≠ 0) :
    HasDerivAt (Y C R) ((Y C R (t + 2 * π / n) - Y C R (t - 2 * π / n)) / (2 * sin (2 * π / n))) t := by
  have hpi := Real.pi_pos
  have hn0 : (0:ℝ) < n := by have : (3:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  set α := 2 * π / n with hα
  have hα0 : 0 < α := by positivity
  have hsa : 0 < sin α := sin_alpha_pos n hn
  have hYc := h.Y_cont
  set D : ℝ → ℝ := fun u => Y C R (u + α) - Y C R (u - α) with hD
  have hDc : Continuous D := by rw [hD]; fun_prop
  set k : ℝ → ℝ := fun u => D u / (2 * sin α * sin u) with hk
  have hkc : ContinuousAt k t := by
    apply ContinuousAt.div hDc.continuousAt (by fun_prop)
    exact mul_ne_zero (by positivity) ht
  set L := D t / (2 * sin α) with hL
  have hLk : L = k t * sin t := by rw [hL, hk]; field_simp
  rw [hasDerivAt_iff_isLittleO]
  set A : ℝ → ℝ := fun s => k t * (cos t - cos s) - (s - t) * L with hA
  set B : ℝ → ℝ := fun s => k s * (cos t - cos s) - (s - t) * L with hB
  have hcos := Real.hasDerivAt_cos t
  have hA_o : A =o[𝓝 t] fun s => s - t := by
    have h1 := (hasDerivAt_iff_isLittleO.mp hcos).const_mul_left (-k t)
    refine h1.congr_left ?_
    intro s; simp only [hA, hLk, smul_eq_mul]; ring
  have hB_o : B =o[𝓝 t] fun s => s - t := by
    have h1 : (fun s => k s - k t) =o[𝓝 t] (fun _ => (1:ℝ)) := by
      rw [isLittleO_one_iff]
      have := hkc.tendsto
      simpa using this.sub_const (k t)
    have h2 : (fun s => cos t - cos s) =O[𝓝 t] fun s => s - t := by
      have := hcos.isBigO_sub
      simpa using this.neg_left
    have h4 := (h1.mul_isBigO h2).congr_right (fun s => one_mul (s - t))
    have h3 := h4.add hA_o
    refine h3.congr_left ?_
    intro s; simp only [hA, hB]; ring
  -- eventual sandwich
  have hev : ∀ᶠ s in 𝓝 t, t - α < s ∧ s < t + α ∧ 0 < sin s * sin t := by
    have e1 : ∀ᶠ s in 𝓝 t, t - α < s := eventually_gt_nhds (by linarith)
    have e2 : ∀ᶠ s in 𝓝 t, s < t + α := eventually_lt_nhds (by linarith)
    have e3 : ∀ᶠ s in 𝓝 t, 0 < sin s * sin t := by
      have : ContinuousAt (fun s => sin s * sin t) t := by fun_prop
      exact this.eventually (eventually_gt_nhds (mul_self_pos.mpr ht))
    filter_upwards [e1, e2, e3] with s h1 h2 h3 using ⟨h1, h2, h3⟩
  have hbound : (fun s => Y C R s - Y C R t - (s - t) • L) =O[𝓝 t] fun s => |A s| + |B s| := by
    apply IsBigO.of_bound 1
    filter_upwards [hev] with s ⟨h1, h2, h3⟩
    have o1 : 2 * sin α * sin t * (Y C R s - Y C R t) ≤ D t * (cos t - cos s) :=
      h.local_opt n hn heq t s h1 h2
    have o2 : 2 * sin α * sin s * (Y C R t - Y C R s) ≤ D s * (cos s - cos t) :=
      h.local_opt n hn heq s t (by linarith) (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (add_nonneg (abs_nonneg (A s)) (abs_nonneg (B s))), smul_eq_mul]
    have kt : k t * (2 * sin α * sin t) = D t := by
      rw [hk]; field_simp
    have ks : k s * (2 * sin α * sin s) = D s := by
      have hs : sin s ≠ 0 := by intro e; rw [e, zero_mul] at h3; exact lt_irrefl _ h3
      rw [hk]; field_simp
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hsneg : sin s < 0 := by
        by_contra hc; push Not at hc; nlinarith
      have up : Y C R s - Y C R t ≤ k s * (cos t - cos s) := by
        rw [← ks] at o2
        have : 0 < -(2 * sin α * sin s) := by nlinarith
        nlinarith
      have lo : k t * (cos t - cos s) ≤ Y C R s - Y C R t := by
        rw [← kt] at o1
        have : 0 < -(2 * sin α * sin t) := by nlinarith
        nlinarith
      simp only [hA, hB]
      rw [abs_le]; constructor
      · have := neg_abs_le (k t * (cos t - cos s) - (s - t) * L)
        have := abs_nonneg (k s * (cos t - cos s) - (s - t) * L)
        linarith
      · have := le_abs_self (k s * (cos t - cos s) - (s - t) * L)
        have := abs_nonneg (k t * (cos t - cos s) - (s - t) * L)
        linarith
    · have hspos : 0 < sin s := by
        by_contra hc; push Not at hc; nlinarith
      have up : Y C R s - Y C R t ≤ k t * (cos t - cos s) := by
        rw [← kt] at o1
        have : 0 < 2 * sin α * sin t := by positivity
        nlinarith
      have lo : k s * (cos t - cos s) ≤ Y C R s - Y C R t := by
        rw [← ks] at o2
        have : 0 < 2 * sin α * sin s := by positivity
        nlinarith
      simp only [hA, hB]
      rw [abs_le]; constructor
      · have := neg_abs_le (k s * (cos t - cos s) - (s - t) * L)
        have := abs_nonneg (k t * (cos t - cos s) - (s - t) * L)
        linarith
      · have := le_abs_self (k t * (cos t - cos s) - (s - t) * L)
        have := abs_nonneg (k s * (cos t - cos s) - (s - t) * L)
        linarith
  exact hbound.trans_isLittleO (hA_o.norm_left.add hB_o.norm_left)

end W3031

namespace W3031
open Real

lemma abs_sin_nat_mul_le (α : ℝ) (hα0 : 0 < α) (hαπ : α < π) :
    ∀ k : ℕ, |sin (k * α)| ≤ k * sin α := by
  have hs : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |sin (k * α) * cos α + cos (k * α) * sin α|
        ≤ |sin (k * α)| * |cos α| + |cos (k * α)| * sin α := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hs]
      _ ≤ |sin (k * α)| * 1 + 1 * sin α := by
          gcongr
          · exact Real.abs_cos_le_one α
          · exact Real.abs_cos_le_one _
      _ ≤ (k + 1) * sin α := by linarith

lemma abs_sin_nat_mul_lt (α : ℝ) (hα0 : 0 < α) (hαπ : α < π) (k : ℕ) (hk : 2 ≤ k) :
    |sin (k * α)| < k * sin α := by
  have hs : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  have hc : |cos α| < 1 := by
    rw [abs_lt]; constructor
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le le_rfl hαπ
      rw [Real.cos_pi] at this; linarith
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ.le hα0
      rw [Real.cos_zero] at this; linarith
  have ih := abs_sin_nat_mul_le α hα0 hαπ j
  push_cast
  rw [add_mul, one_mul, Real.sin_add]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  rcases eq_or_ne (sin (j * α)) 0 with h0 | h0
  · rw [h0, zero_mul, zero_add, abs_mul, abs_of_pos hs]
    have := Real.abs_cos_le_one (j * α)
    nlinarith
  · have hpos : 0 < |sin (j * α)| := abs_pos.mpr h0
    calc |sin (j * α) * cos α + cos (j * α) * sin α|
        ≤ |sin (j * α)| * |cos α| + |cos (j * α)| * sin α := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hs]
      _ < |sin (j * α)| * 1 + 1 * sin α := by
          have := Real.abs_cos_le_one (j * α)
          have h1 : |sin (j * α)| * |cos α| < |sin (j * α)| * 1 := mul_lt_mul_of_pos_left hc hpos
          nlinarith
      _ ≤ (j + 1) * sin α := by linarith

lemma int_mul_sin_ne (α : ℝ) (hα0 : 0 < α) (hαπ : α < π) (k : ℤ) (hk : 2 ≤ |k|) :
    (k : ℝ) * sin α - sin (k * α) ≠ 0 := by
  have hs : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  rcases le_or_gt 0 k with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hm : 2 ≤ m := by rw [abs_of_nonneg h0] at hk; exact_mod_cast hk
    have := abs_sin_nat_mul_lt α hα0 hαπ m hm
    have := le_abs_self (sin (m * α))
    push_cast
    intro e; linarith
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h0.le
    subst hm
    have hm2 : 2 ≤ m := by rw [abs_neg] at hk; exact_mod_cast hk
    have := abs_sin_nat_mul_lt α hα0 hαπ m hm2
    have := neg_abs_le (sin (m * α))
    push_cast
    rw [show -(m:ℝ) * α = -(m * α) by ring, Real.sin_neg]
    have := le_abs_self (sin (m * α))
    intro e; linarith

end W3031

namespace W3031
open Real

noncomputable def ee (k : ℤ) (t : ℝ) : ℂ := Complex.exp ((-(k : ℂ) * Complex.I) * t)

lemma ee_deriv (k : ℤ) (t : ℝ) : HasDerivAt (ee k) ((-(k : ℂ) * Complex.I) * ee k t) t := by
  unfold ee
  have h1 : HasDerivAt (fun s : ℝ => ((-(k : ℂ) * Complex.I) * (s : ℂ))) (-(k : ℂ) * Complex.I) t := by
    have := ((hasDerivAt_id t).ofReal_comp).const_mul (-(k : ℂ) * Complex.I)
    simpa using this
  have := h1.cexp
  convert this using 1
  ring

lemma ee_cont (k : ℤ) : Continuous (ee k) := by unfold ee; fun_prop

lemma ee_add (k : ℤ) (s a : ℝ) : ee k (s + a) = ee k s * Complex.exp ((-(k : ℂ) * Complex.I) * a) := by
  unfold ee; rw [← Complex.exp_add]; push_cast; ring_nf

lemma ee_periodic (k : ℤ) : Function.Periodic (ee k) (2 * π) := by
  intro s
  rw [ee_add]
  have : (-(k : ℂ) * Complex.I) * ((2 * π : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma ee_zero (k : ℤ) : ee k 0 = 1 := by simp [ee]

lemma shift_int (Z : ℝ → ℝ) (hZc : Continuous Z) (hZp : Function.Periodic Z (2 * π)) (k : ℤ) (a : ℝ) :
    ∫ t in (0)..(2 * π), (Z (t + a) : ℂ) * ee k t =
      Complex.exp ((-(k : ℂ) * Complex.I) * ((-a : ℝ) : ℂ)) * ∫ t in (0)..(2 * π), (Z t : ℂ) * ee k t := by
  set F : ℝ → ℂ := fun s => (Z s : ℂ) * ee k s with hF
  have hFp : Function.Periodic F (2 * π) := by
    intro s; simp only [hF]; rw [hZp, ee_periodic]
  have hz : Complex.exp ((-(k : ℂ) * Complex.I) * ((-a : ℝ) : ℂ)) *
      Complex.exp ((-(k : ℂ) * Complex.I) * (a : ℂ)) = 1 := by
    rw [← Complex.exp_add]; push_cast; ring_nf; simp
  have e1 : ∀ t, (Z (t + a) : ℂ) * ee k t =
      Complex.exp ((-(k : ℂ) * Complex.I) * ((-a : ℝ) : ℂ)) * F (t + a) := by
    intro t; simp only [hF]
    rw [ee_add k t a]
    linear_combination (-((Z (t + a) : ℂ) * ee k t)) * hz
  simp_rw [e1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right F a, zero_add,
    add_comm (2 * π) a, hFp.intervalIntegral_add_eq a 0, zero_add]

lemma coeff_zero (Z : ℝ → ℝ) (α : ℝ) (hα0 : 0 < α) (hαπ : α < π) (hZc : Continuous Z)
    (hZp : Function.Periodic Z (2 * π))
    (hZd : ∀ t, sin t ≠ 0 → HasDerivAt Z ((Z (t + α) - Z (t - α)) / (2 * sin α)) t)
    (k : ℤ) (hk : 2 ≤ |k|) : ∫ t in (0)..(2 * π), (Z t : ℂ) * ee k t = 0 := by
  have hpi := Real.pi_pos
  have hsa : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  set c0 : ℂ := -(k : ℂ) * Complex.I with hc0
  set Z' : ℝ → ℝ := fun t => (Z (t + α) - Z (t - α)) / (2 * sin α) with hZ'
  have hZ'c : Continuous Z' := by rw [hZ']; fun_prop
  have ibp : ∀ a b : ℝ, a < b → (∀ x ∈ Ioo a b, sin x ≠ 0) →
      ∫ t in a..b, (Z t : ℂ) * (c0 * ee k t) =
        (Z b : ℂ) * ee k b - (Z a : ℂ) * ee k a - ∫ t in a..b, (Z' t : ℂ) * ee k t := by
    intro a b hab hs
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · exact (Complex.continuous_ofReal.comp hZc).continuousOn
    · exact (ee_cont k).continuousOn
    · intro x hx
      rw [min_eq_left hab.le, max_eq_right hab.le] at hx
      exact (hZd x (hs x hx)).ofReal_comp
    · intro x _; exact ee_deriv k x
    · exact (Complex.continuous_ofReal.comp hZ'c).intervalIntegrable _ _
    · exact ((continuous_const.mul (ee_cont k))).intervalIntegrable _ _
  have i1 := ibp 0 π hpi (fun x hx => (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne')
  have i2 := ibp π (2 * π) (by linarith) (fun x hx => by
    have : 0 < sin (x - π) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    rw [Real.sin_sub_pi] at this; linarith)
  have hint1 : ∀ a b : ℝ, IntervalIntegrable (fun t => (Z t : ℂ) * (c0 * ee k t)) MeasureTheory.volume a b :=
    fun a b => ((Complex.continuous_ofReal.comp hZc).mul (continuous_const.mul (ee_cont k))).intervalIntegrable _ _
  have hint2 : ∀ a b : ℝ, IntervalIntegrable (fun t => (Z' t : ℂ) * ee k t) MeasureTheory.volume a b :=
    fun a b => ((Complex.continuous_ofReal.comp hZ'c).mul (ee_cont k)).intervalIntegrable _ _
  have whole : ∫ t in (0)..(2 * π), (Z t : ℂ) * (c0 * ee k t) =
      -∫ t in (0)..(2 * π), (Z' t : ℂ) * ee k t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint1 0 π) (hint1 π (2 * π)), i1, i2,
      ← intervalIntegral.integral_add_adjacent_intervals (hint2 0 π) (hint2 π (2 * π))]
    have : (Z (2 * π) : ℂ) * ee k (2 * π) = (Z 0 : ℂ) * ee k 0 := by
      have e1 : Z (2 * π) = Z 0 := by simpa using hZp 0
      have e2 : ee k (2 * π) = ee k 0 := by simpa using ee_periodic k 0
      rw [e1, e2]
    rw [this]; ring
  set c := ∫ t in (0)..(2 * π), (Z t : ℂ) * ee k t with hc
  have lhs : ∫ t in (0)..(2 * π), (Z t : ℂ) * (c0 * ee k t) = c0 * c := by
    rw [hc, ← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  have rhs : ∫ t in (0)..(2 * π), (Z' t : ℂ) * ee k t =
      (1 / (2 * sin α) : ℂ) * (Complex.exp (c0 * ((-α : ℝ) : ℂ)) * c - Complex.exp (c0 * (α : ℂ)) * c) := by
    have s1 := shift_int Z hZc hZp k α
    have s2 := shift_int Z hZc hZp k (-α)
    simp only [neg_neg] at s2
    rw [← hc0, ← hc] at s1 s2
    rw [← s1, ← s2, ← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul]
    · congr 1; funext t; simp only [hZ']; push_cast; ring_nf
    · exact ((Complex.continuous_ofReal.comp (hZc.comp (continuous_add_const α))).mul (ee_cont k)).intervalIntegrable _ _
    · exact ((Complex.continuous_ofReal.comp (hZc.comp (continuous_add_const (-α)))).mul (ee_cont k)).intervalIntegrable _ _
  rw [lhs, rhs] at whole
  have hexp : Complex.exp (c0 * ((-α : ℝ) : ℂ)) - Complex.exp (c0 * (α : ℂ)) = 2 * Complex.I * (sin (k * α) : ℂ) := by
    have a1 : c0 * ((-α : ℝ) : ℂ) = ((k * α : ℝ) : ℂ) * Complex.I := by rw [hc0]; push_cast; ring
    have a2 : c0 * (α : ℂ) = ((-(k * α) : ℝ) : ℂ) * Complex.I := by rw [hc0]; push_cast; ring
    rw [a1, a2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have key : ((k : ℂ) * (sin α : ℂ) - (sin (k * α) : ℂ)) * c = 0 := by
    have hs0 : (sin α : ℂ) ≠ 0 := by exact_mod_cast hsa.ne'
    have : c0 * c = -((1 / (2 * sin α) : ℂ) * ((Complex.exp (c0 * ((-α : ℝ) : ℂ)) - Complex.exp (c0 * (α : ℂ))) * c)) := by
      rw [whole]; ring
    rw [hexp, hc0] at this
    field_simp at this
    linear_combination (-1:ℂ) * this
  rcases mul_eq_zero.mp key with h | h
  · exfalso
    have := int_mul_sin_ne α hα0 hαπ k hk
    apply this
    exact_mod_cast h
  · exact h

end W3031

namespace W3031
open Real

lemma fourier_unique (Z : ℝ → ℝ) (hZc : Continuous Z) (hZp : Function.Periodic Z (2 * π))
    (hc : ∀ k : ℤ, ∫ t in (0)..(2 * π), (Z t : ℂ) * ee k t = 0) : ∀ t, Z t = 0 := by
  have hpi := Real.pi_pos
  have hT : 0 < 2 * π := by positivity
  have : Fact (0 < 2 * π) := ⟨hT⟩
  set g : ℝ → ℂ := fun t => (Z t : ℂ) with hg
  have hg0 : g 0 = g (0 + 2 * π) := by simp only [hg, zero_add]; rw [show Z (2 * π) = Z (0 + 2 * π) by ring_nf, hZp]
  have hgc : ContinuousOn g (Icc 0 (0 + 2 * π)) := (Complex.continuous_ofReal.comp hZc).continuousOn
  set f : C(AddCircle (2 * π), ℂ) := ⟨AddCircle.liftIco (2 * π) 0 g, AddCircle.liftIco_continuous hg0 hgc⟩
  have hf_eval : ∀ x ∈ Icc (0:ℝ) (2 * π), f (x : AddCircle (2 * π)) = g x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · subst h1
      have : ((2 * π : ℝ) : AddCircle (2 * π)) = ((0 : ℝ) : AddCircle (2 * π)) := by
        rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
      show AddCircle.liftIco (2 * π) 0 g _ = _
      rw [this, AddCircle.liftIco_coe_apply (by simp [hT])]
      simpa using hg0
    · show AddCircle.liftIco (2 * π) 0 g _ = _
      rw [AddCircle.liftIco_coe_apply ⟨hx.1, by simpa using h1⟩]
  have hcoef : ∀ k : ℤ, fourierCoeff f k = 0 := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral f k 0, zero_add]
    have : ∫ x in (0)..(2 * π), (fourier (-k)) (x : AddCircle (2 * π)) • f x =
        ∫ x in (0)..(2 * π), (Z x : ℂ) * ee k x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hT.le] at hx
      simp only
      rw [hf_eval x hx, fourier_coe_apply, smul_eq_mul, mul_comm]
      simp only [hg, ee]
      congr 2
      push_cast
      field_simp
    rw [this, hc k, smul_zero]
  have hsum : Summable (fourierCoeff f) := by
    have : fourierCoeff f = fun _ => 0 := funext hcoef
    rw [this]; exact summable_zero
  have hzero : ∀ x : AddCircle (2 * π), f x = 0 := by
    intro x
    have := has_pointwise_sum_fourier_series_of_summable hsum x
    simp only [hcoef, zero_smul] at this
    exact (hasSum_zero.unique this).symm
  intro t
  have hmem := toIcoMod_mem_Ico' hT t
  have e1 : Z t = Z (toIcoMod hT 0 t) := by
    rw [← self_sub_toIcoDiv_zsmul hT 0 t]
    exact (hZp.sub_zsmul_eq _).symm
  have e2 := hf_eval (toIcoMod hT 0 t) ⟨hmem.1, hmem.2.le⟩
  rw [hzero] at e2
  rw [e1]
  have : ((Z (toIcoMod hT 0 t) : ℝ) : ℂ) = 0 := e2.symm
  exact_mod_cast this

end W3031

namespace W3031
open Real

lemma cplx_int (f : ℝ → ℝ) (hf : Continuous f) (k : ℤ) :
    ∫ t in (0)..(2 * π), (f t : ℂ) * ee k t =
      ((∫ t in (0)..(2 * π), f t * cos (k * t) : ℝ) : ℂ) -
        Complex.I * ((∫ t in (0)..(2 * π), f t * sin (k * t) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · congr 1; funext t
    simp only [ee]
    have : (-(k : ℂ) * Complex.I) * (t : ℂ) = ((-(k * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast; ring
  · exact (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t => f t * cos (k * t))).intervalIntegrable _ _
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun t => f t * sin (k * t)))).intervalIntegrable _ _

lemma intT0 (a0 a1 b1 : ℝ) : ∫ t in (0)..(2 * π), (a0 + a1 * cos t + b1 * sin t) = 2 * π * a0 := by
  have hd : ∀ x ∈ uIcc 0 (2 * π), HasDerivAt (fun t => a0 * t + a1 * sin t - b1 * cos t)
      (a0 + a1 * cos x + b1 * sin x) x := by
    intro x _
    have := (((hasDerivAt_id' x).const_mul a0).add ((hasDerivAt_sin x).const_mul a1)).sub
      ((hasDerivAt_cos x).const_mul b1)
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t => a0 + a1 * cos t + b1 * sin t).intervalIntegrable _ _)]
  simp; ring

lemma intTc (a0 a1 b1 : ℝ) :
    ∫ t in (0)..(2 * π), (a0 + a1 * cos t + b1 * sin t) * cos t = π * a1 := by
  have hd : ∀ x ∈ uIcc 0 (2 * π), HasDerivAt
      (fun t => a0 * sin t + a1 * ((t + sin t * cos t) / 2) + b1 * (sin t * sin t / 2))
      ((a0 + a1 * cos x + b1 * sin x) * cos x) x := by
    intro x _
    have := (((hasDerivAt_sin x).const_mul a0).add
      ((((hasDerivAt_id' x).add ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).div_const 2).const_mul a1)).add
      ((((hasDerivAt_sin x).mul (hasDerivAt_sin x)).div_const 2).const_mul b1)
    exact this.congr_deriv (by linear_combination (-(a1 / 2)) * sin_sq_add_cos_sq x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t => (a0 + a1 * cos t + b1 * sin t) * cos t).intervalIntegrable _ _)]
  simp; ring

lemma intTs (a0 a1 b1 : ℝ) :
    ∫ t in (0)..(2 * π), (a0 + a1 * cos t + b1 * sin t) * sin t = π * b1 := by
  have hd : ∀ x ∈ uIcc 0 (2 * π), HasDerivAt
      (fun t => -(a0 * cos t) + a1 * (sin t * sin t / 2) + b1 * ((t - sin t * cos t) / 2))
      ((a0 + a1 * cos x + b1 * sin x) * sin x) x := by
    intro x _
    have := ((((hasDerivAt_cos x).const_mul a0).neg).add
      ((((hasDerivAt_sin x).mul (hasDerivAt_sin x)).div_const 2).const_mul a1)).add
      ((((hasDerivAt_id' x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).div_const 2).const_mul b1)
    exact this.congr_deriv (by linear_combination (-(b1 / 2)) * sin_sq_add_cos_sq x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t => (a0 + a1 * cos t + b1 * sin t) * sin t).intervalIntegrable _ _)]
  simp; ring

lemma trig_form (Y : ℝ → ℝ) (α : ℝ) (hα0 : 0 < α) (hαπ : α < π) (hYc : Continuous Y)
    (hYp : Function.Periodic Y (2 * π))
    (hYd : ∀ t, sin t ≠ 0 → HasDerivAt Y ((Y (t + α) - Y (t - α)) / (2 * sin α)) t) :
    ∃ a0 a1 b1 : ℝ, ∀ t, Y t = a0 + a1 * cos t + b1 * sin t := by
  have hpi := Real.pi_pos
  have hsa : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  set a0 := (1 / (2 * π)) * ∫ t in (0)..(2 * π), Y t with ha0
  set a1 := (1 / π) * ∫ t in (0)..(2 * π), Y t * cos t with ha1
  set b1 := (1 / π) * ∫ t in (0)..(2 * π), Y t * sin t with hb1
  refine ⟨a0, a1, b1, ?_⟩
  set T : ℝ → ℝ := fun t => a0 + a1 * cos t + b1 * sin t with hT
  have hTc : Continuous T := by rw [hT]; fun_prop
  have hTp : Function.Periodic T (2 * π) := by
    intro t; simp only [hT, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hTd : ∀ t, sin t ≠ 0 → HasDerivAt T ((T (t + α) - T (t - α)) / (2 * sin α)) t := by
    intro t _
    have h1 : HasDerivAt T (0 + a1 * (-sin t) + b1 * cos t) t :=
      ((hasDerivAt_const t a0).add ((Real.hasDerivAt_cos t).const_mul a1)).add
        ((Real.hasDerivAt_sin t).const_mul b1)
    convert h1 using 1
    simp only [hT, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    field_simp
    ring
  set Z : ℝ → ℝ := fun t => Y t - T t with hZ
  have hZc : Continuous Z := hYc.sub hTc
  have hZp : Function.Periodic Z (2 * π) := by intro t; simp only [hZ, hYp t, hTp t]
  have hall : ∀ k : ℤ, ∫ t in (0)..(2 * π), (Z t : ℂ) * ee k t = 0 := by
    intro k
    have hsplit : ∫ t in (0)..(2 * π), (Z t : ℂ) * ee k t =
        (∫ t in (0)..(2 * π), (Y t : ℂ) * ee k t) - ∫ t in (0)..(2 * π), (T t : ℂ) * ee k t := by
      rw [← intervalIntegral.integral_sub]
      · congr 1; funext t; simp only [hZ]; push_cast; ring
      · exact ((Complex.continuous_ofReal.comp hYc).mul (ee_cont k)).intervalIntegrable _ _
      · exact ((Complex.continuous_ofReal.comp hTc).mul (ee_cont k)).intervalIntegrable _ _
    rcases le_or_gt 2 |k| with hk | hk
    · rw [hsplit, coeff_zero Y α hα0 hαπ hYc hYp hYd k hk, coeff_zero T α hα0 hαπ hTc hTp hTd k hk,
        sub_zero]
    · -- |k| ≤ 1
      have hk' : k = -1 ∨ k = 0 ∨ k = 1 := by
        have := abs_lt.mp hk; omega
      have iY : IntervalIntegrable Y volume 0 (2 * π) := hYc.intervalIntegrable _ _
      have iT : IntervalIntegrable T volume 0 (2 * π) := hTc.intervalIntegrable _ _
      have hT0 : ∫ t in (0)..(2 * π), T t = 2 * π * a0 := intT0 a0 a1 b1
      have hTc' : ∫ t in (0)..(2 * π), T t * cos t = π * a1 := intTc a0 a1 b1
      have hTs' : ∫ t in (0)..(2 * π), T t * sin t = π * b1 := intTs a0 a1 b1
      have i0 : ∫ t in (0)..(2 * π), Z t = 0 := by
        rw [intervalIntegral.integral_sub iY iT, hT0, ha0]
        field_simp; ring
      have ic : ∫ t in (0)..(2 * π), Z t * cos t = 0 := by
        have e : (fun t => Z t * cos t) = fun t => Y t * cos t - T t * cos t := by
          funext t; simp only [hZ]; ring
        rw [e, intervalIntegral.integral_sub ((by fun_prop : Continuous fun t => Y t * cos t).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t => T t * cos t).intervalIntegrable _ _), hTc', ha1]
        field_simp; ring
      have is : ∫ t in (0)..(2 * π), Z t * sin t = 0 := by
        have e : (fun t => Z t * sin t) = fun t => Y t * sin t - T t * sin t := by
          funext t; simp only [hZ]; ring
        rw [e, intervalIntegral.integral_sub ((by fun_prop : Continuous fun t => Y t * sin t).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t => T t * sin t).intervalIntegrable _ _), hTs', hb1]
        field_simp; ring
      rw [cplx_int Z hZc k]
      rcases hk' with rfl | rfl | rfl
      · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Real.cos_neg, Real.sin_neg, mul_neg,
          intervalIntegral.integral_neg]
        rw [ic, is]; simp
      · simp only [Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
        rw [i0]; simp
      · simp only [Int.cast_one, one_mul]
        rw [ic, is]; simp
  intro t
  have := fourier_unique Z hZc hZp hall t
  simp only [hZ, hT] at this
  linarith

end W3031

namespace W3031
open Real

noncomputable def ex (t : ℝ) : Pl := !₂[cos t, sin t]

lemma ex0 (t : ℝ) : ex t 0 = cos t := by simp [ex]
lemma ex1 (t : ℝ) : ex t 1 = sin t := by simp [ex]

/-- linear map with columns u, c -/
noncomputable def colL (u c : Pl) : Pl →ₗ[ℝ] Pl := Matrix.toEuclideanLin !![u 0, c 0; u 1, c 1]

lemma colL_apply (u c x : Pl) : colL u c x = x 0 • u + x 1 • c := by
  ext i; fin_cases i <;> simp [colL, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma colL_det (u c : Pl) : LinearMap.det (colL u c) = u 0 * c 1 - c 0 * u 1 := by
  rw [colL, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_fin_two_of]

def Dl : Set Pl := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

lemma Dl_closed : IsClosed Dl := by
  have c0 : Continuous fun x : Pl => x 0 := by fun_prop
  have c1 : Continuous fun x : Pl => x 1 := by fun_prop
  exact (isClosed_le continuous_const c0).inter ((isClosed_le continuous_const c1).inter
    (isClosed_le (c0.add c1) continuous_const))

lemma Dl_convex : Convex ℝ Dl := by
  intro x hx y hy a b ha hb hab
  simp only [Dl, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma vol_Dl : volume Dl = ENNReal.ofReal (1 / 2) := by
  rw [vol_pl Dl Dl_closed.measurableSet]
  have hfx : ∀ x, volume {y : ℝ | (!₂[x, y] : Pl) ∈ Dl} =
      (Set.Icc 0 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · rw [indicator_of_mem hx]
      have : {y : ℝ | (!₂[x, y] : Pl) ∈ Dl} = Icc 0 (1 - x) := by
        ext y; simp only [Dl, Set.mem_ofPred_eq, Set.mem_Icc]
        simp
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨hx.1, h1, by linarith⟩
      rw [this, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hx]
      have : {y : ℝ | (!₂[x, y] : Pl) ∈ Dl} = ∅ := by
        ext y; simp only [Dl, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        simp
        intro h0 h1
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hx | hx
        · linarith
        · linarith
      rw [this, measure_empty]
  simp_rw [hfx]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (f := fun _ => (1:ℝ)) (g := fun x : ℝ => x) intervalIntegrable_const
        (continuous_id.intervalIntegrable 0 1), integral_id]
    simp; norm_num
  · exact (by fun_prop : Continuous fun x : ℝ => 1 - x).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Pi.zero_apply]
    linarith [hx.2]

def tri (u c : Pl) : Set Pl := colL u c '' Dl

lemma mem_tri (u c p : Pl) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hp : p = a • u + b • c) : p ∈ tri u c := by
  refine ⟨!₂[a, b], ?_, ?_⟩
  · simp only [Dl, Set.mem_ofPred_eq]; simp; exact ⟨ha, hb, hab⟩
  · rw [colL_apply, hp]; simp

lemma vol_tri (u c : Pl) : volume (tri u c) = ENNReal.ofReal (|u 0 * c 1 - c 0 * u 1| / 2) := by
  rw [tri, MeasureTheory.Measure.addHaar_image_linearMap, colL_det, vol_Dl,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  ring_nf

lemma tri_convex (u c : Pl) : Convex ℝ (tri u c) := Dl_convex.linear_image (colL u c)

end W3031

namespace W3031
open Real

lemma norm_sq_pl (x : Pl) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]

lemma norm_ex (t : ℝ) : ‖ex t‖ = 1 := by
  have h : ‖ex t‖ ^ 2 = 1 := by rw [norm_sq_pl, ex0, ex1, cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (ex t)]

def dt (u x : Pl) : ℝ := u 0 * x 1 - u 1 * x 0

lemma dt_ex (a b : ℝ) : dt (ex a) (ex b) = sin (b - a) := by
  simp only [dt, ex0, ex1, sin_sub]; ring

lemma dt_smul_add (u p q : Pl) (a b : ℝ) : dt u (a • p + b • q) = a * dt u p + b * dt u q := by
  simp only [dt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma dt_smul (u p : Pl) (a : ℝ) : dt u (a • p) = a * dt u p := by
  simp only [dt, PiLp.smul_apply, smul_eq_mul]; ring

noncomputable def fk (θ : ℕ → ℝ) (k : ℕ) (p : Pl) : ℝ :=
  dt (ex (θ (k+1)) - ex (θ k)) p - dt (ex (θ (k+1)) - ex (θ k)) (ex (θ k))

lemma fk_smul_ex (θ : ℕ → ℝ) (k : ℕ) (r t : ℝ) :
    fk θ k (r • ex t) = r * (sin (t - θ (k+1)) - sin (t - θ k)) + sin (θ (k+1) - θ k) := by
  simp only [fk, dt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ex0, ex1, sin_sub]; ring

def Qs (n : ℕ) (θ : ℕ → ℝ) : Set Pl := {p | ‖p‖ ≤ 1 ∧
  (∀ k < n, θ (k+1) - θ k ≤ π → 0 ≤ fk θ k p) ∧
  (∀ k < n, π < θ (k+1) - θ k → dt (ex (θ k)) p ≤ 0 ∧ 0 ≤ dt (ex (θ (k+1))) p)}

lemma Qs_convex (n : ℕ) (θ : ℕ → ℝ) : Convex ℝ (Qs n θ) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · calc ‖a • p + b • q‖ ≤ ‖a • p‖ + ‖b • q‖ := norm_add_le _ _
      _ = a * ‖p‖ + b * ‖q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by rw [mul_one, mul_one, hab]
  · intro k hk hg
    have h1 := hp2 k hk hg
    have h2 := hq2 k hk hg
    simp only [fk] at h1 h2 ⊢
    rw [dt_smul_add]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha h1, mul_nonneg hb h2]
  · intro k hk hg
    obtain ⟨h1, h2⟩ := hp3 k hk hg
    obtain ⟨h3, h4⟩ := hq3 k hk hg
    rw [dt_smul_add, dt_smul_add]
    constructor
    · nlinarith [mul_nonneg ha (neg_nonneg.mpr h1), mul_nonneg hb (neg_nonneg.mpr h3)]
    · nlinarith [mul_nonneg ha h2, mul_nonneg hb h4]

structure Srt (n : ℕ) (θ : ℕ → ℝ) : Prop where
  three : 3 ≤ n
  mono : ∀ i j, i ≤ j → j ≤ n → θ i ≤ θ j
  wrap : θ n = θ 0 + 2 * π

lemma sinA (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ π) : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi h0 h1
lemma sinB (x : ℝ) (h0 : -π ≤ x) (h1 : x ≤ 0) : sin x ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le h1 h0
lemma sinC (x : ℝ) (h0 : π ≤ x) (h1 : x ≤ 2 * π) : sin x ≤ 0 := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := x - π) (by linarith) (by linarith)
  rw [sin_sub_pi] at this; linarith
lemma sinD (x : ℝ) (h0 : -(2 * π) ≤ x) (h1 : x ≤ -π) : 0 ≤ sin x := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := x + 2 * π) (by linarith) (by linarith)
  rwa [sin_add_two_pi] at this

lemma three_sin (x g : ℝ) :
    sin (x - g) + sin g - sin x = 4 * sin (g / 2) * sin (x / 2) * sin ((x - g) / 2) := by
  have e1 : sin (x - g) = sin (2 * ((x - g) / 2)) := by ring_nf
  have e2 : sin g = sin (2 * (g / 2)) := by ring_nf
  have e3 : sin x = sin (2 * (x / 2)) := by ring_nf
  have e4 : (x - g) / 2 = x / 2 - g / 2 := by ring
  rw [e1, e2, e3, e4, sin_two_mul, sin_two_mul, sin_two_mul, sin_sub, cos_sub]
  linear_combination (2 * sin (x / 2) * cos (x / 2)) * sin_sq_add_cos_sq (g / 2) -
    (2 * sin (g / 2) * cos (g / 2)) * sin_sq_add_cos_sq (x / 2)

lemma pos_rel {n : ℕ} {θ : ℕ → ℝ} (hS : Srt n θ) {m k : ℕ} (hm : m < n) (hk : k < n) :
    (θ (k+1) - θ k - 2 * π ≤ θ m - θ k ∧ θ m - θ k ≤ 0) ∨
      (θ (k+1) - θ k ≤ θ m - θ k ∧ θ m - θ k ≤ 2 * π) := by
  have w := hS.wrap
  rcases le_or_gt m k with h | h
  · left
    have a1 := hS.mono m k h hk.le
    have a2 := hS.mono 0 m (Nat.zero_le _) hm.le
    have a3 := hS.mono (k+1) n (by omega) le_rfl
    constructor <;> linarith
  · right
    have a1 := hS.mono (k+1) m (by omega) hm.le
    have a2 := hS.mono m n hm.le le_rfl
    have a3 := hS.mono 0 k (Nat.zero_le _) hk.le
    constructor <;> linarith

lemma pt_Q {n : ℕ} {θ : ℕ → ℝ} (hS : Srt n θ) {m : ℕ} (hm : m < n) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) : ρ • ex (θ m) ∈ Qs n θ := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, norm_ex, Real.norm_of_nonneg h0, mul_one]; exact h1
  · intro k hk hg
    have hg0 : 0 ≤ θ (k+1) - θ k := by linarith [hS.mono k (k+1) (by omega) (by omega)]
    rw [fk_smul_ex]
    have e : θ m - θ (k+1) = (θ m - θ k) - (θ (k+1) - θ k) := by ring
    rw [e]
    have hsg : 0 ≤ sin (θ (k+1) - θ k) := sinA _ hg0 hg
    have key : 0 ≤ sin ((θ m - θ k) - (θ (k+1) - θ k)) + sin (θ (k+1) - θ k) - sin (θ m - θ k) := by
      rw [three_sin]
      have s1 : 0 ≤ sin ((θ (k+1) - θ k) / 2) := sinA _ (by linarith) (by linarith)
      rcases pos_rel hS hm hk with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · have s2 : sin ((θ m - θ k) / 2) ≤ 0 := sinB _ (by linarith) (by linarith)
        have s3 : sin (((θ m - θ k) - (θ (k+1) - θ k)) / 2) ≤ 0 := sinB _ (by linarith) (by linarith)
        have := mul_nonneg s1 (mul_nonneg (neg_nonneg.mpr s2) (neg_nonneg.mpr s3))
        nlinarith [this]
      · have s2 : 0 ≤ sin ((θ m - θ k) / 2) := sinA _ (by linarith) (by linarith)
        have s3 : 0 ≤ sin (((θ m - θ k) - (θ (k+1) - θ k)) / 2) := sinA _ (by linarith) (by linarith)
        have := mul_nonneg s1 (mul_nonneg s2 s3)
        nlinarith [this]
    nlinarith [mul_nonneg h0 key, mul_nonneg (sub_nonneg.mpr h1) hsg]
  · intro k hk hg
    rw [dt_smul, dt_smul, dt_ex, dt_ex]
    have e : θ m - θ (k+1) = (θ m - θ k) - (θ (k+1) - θ k) := by ring
    rw [e]
    rcases pos_rel hS hm hk with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have s1 : sin (θ m - θ k) ≤ 0 := sinB _ (by linarith) (by linarith)
      have s2 : 0 ≤ sin ((θ m - θ k) - (θ (k+1) - θ k)) := sinD _ (by linarith) (by linarith)
      exact ⟨mul_nonpos_of_nonneg_of_nonpos h0 s1, mul_nonneg h0 s2⟩
    · have s1 : sin (θ m - θ k) ≤ 0 := sinC _ (by linarith) (by linarith)
      have s2 : 0 ≤ sin ((θ m - θ k) - (θ (k+1) - θ k)) := sinA _ (by linarith) (by linarith)
      exact ⟨mul_nonpos_of_nonneg_of_nonpos h0 s1, mul_nonneg h0 s2⟩

end W3031

namespace W3031
open Real

lemma polar (p : Pl) : ∃ ψ, -π < ψ ∧ ψ ≤ π ∧ p = ‖p‖ • ex ψ := by
  set z : ℂ := ⟨p 0, p 1⟩ with hz
  have hn : ‖p‖ = ‖z‖ := by
    have h1 := norm_sq_pl p
    have h2 : ‖z‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hz]; ring
    exact (pow_left_inj₀ (norm_nonneg p) (norm_nonneg z) two_ne_zero).mp (by rw [h1, h2])
  refine ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_⟩
  ext i; fin_cases i
  · show p 0 = (‖p‖ • ex _) 0
    rw [PiLp.smul_apply, smul_eq_mul, ex0, hn, Complex.norm_mul_cos_arg]
  · show p 1 = (‖p‖ • ex _) 1
    rw [PiLp.smul_apply, smul_eq_mul, ex1, hn, Complex.norm_mul_sin_arg]

lemma angle_shift (a ψ : ℝ) : ∃ ψ', a ≤ ψ' ∧ ψ' < a + 2 * π ∧ ex ψ' = ex ψ := by
  have hT : (0:ℝ) < 2 * π := by have := Real.pi_pos; positivity
  refine ⟨toIcoMod hT a ψ, (toIcoMod_mem_Ico hT a ψ).1, (toIcoMod_mem_Ico hT a ψ).2, ?_⟩
  have : toIcoMod hT a ψ = ψ - ((toIcoDiv hT a ψ : ℤ) : ℝ) * (2 * π) := by
    rw [toIcoMod, zsmul_eq_mul]
  rw [this]
  simp only [ex, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

lemma pl_ext (p q : Pl) (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma rep_identity (t g d r : ℝ) (hs : sin g ≠ 0) :
    r • ex (t + d) = (r * sin (g - d) / sin g) • ex t + (r * sin d / sin g) • ex (t + g) := by
  apply pl_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ex0, sin_sub, cos_add]
    field_simp
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ex1, sin_sub, sin_add]
    field_simp
    ring

noncomputable def cc (θ : ℕ → ℝ) (k : ℕ) : Pl := if θ (k+1) - θ k ≤ π then ex (θ (k+1)) else 0

lemma Q_sub {n : ℕ} {θ : ℕ → ℝ} (hS : Srt n θ) (hnd : ∀ k < n, θ (k+1) - θ k < 2 * π) {p : Pl}
    (hp : p ∈ Qs n θ) : ∃ k < n, p ∈ tri (ex (θ k)) (cc θ k) := by
  have hpi := Real.pi_pos
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have hn := hS.three
  by_cases hp0 : p = 0
  · exact ⟨0, by omega, mem_tri _ _ _ 0 0 le_rfl le_rfl (by norm_num) (by rw [hp0]; simp)⟩
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  obtain ⟨ψ, -, -, hψ⟩ := polar p
  obtain ⟨ψ', h1, h2, he⟩ := angle_shift (θ 0) ψ
  rw [← he] at hψ
  obtain ⟨r, hr_eq⟩ : ∃ r, r = ‖p‖ := ⟨_, rfl⟩
  rw [← hr_eq] at hψ hr hp1
  have hkle : Nat.findGreatest (fun k => θ k ≤ ψ') (n - 1) ≤ n - 1 := Nat.findGreatest_le _
  have hk1 : θ (Nat.findGreatest (fun k => θ k ≤ ψ') (n - 1)) ≤ ψ' :=
    Nat.findGreatest_spec (P := fun k => θ k ≤ ψ') (Nat.zero_le _) h1
  have hk2 : ψ' < θ (Nat.findGreatest (fun k => θ k ≤ ψ') (n - 1) + 1) := by
    rcases Nat.lt_or_ge (Nat.findGreatest (fun k => θ k ≤ ψ') (n - 1) + 1) n with hlt | hge
    · have := Nat.findGreatest_is_greatest (P := fun k => θ k ≤ ψ')
        (Nat.lt_succ_self (Nat.findGreatest (fun k => θ k ≤ ψ') (n - 1))) (by omega)
      push Not at this; exact this
    · have : Nat.findGreatest (fun k => θ k ≤ ψ') (n - 1) + 1 = n := by omega
      rw [this, hS.wrap]; exact h2
  generalize Nat.findGreatest (fun k => θ k ≤ ψ') (n - 1) = k at hkle hk1 hk2
  have hkn : k < n := by omega
  refine ⟨k, hkn, ?_⟩
  have hδ0 : 0 ≤ ψ' - θ k := by linarith
  have hδγ : ψ' - θ k < θ (k+1) - θ k := by linarith
  by_cases hγπ : θ (k+1) - θ k ≤ π
  · have hcc : cc θ k = ex (θ (k+1)) := if_pos hγπ
    rw [hcc]
    have hf := hp2 k hkn hγπ
    rw [hψ, fk_smul_ex] at hf
    have eA : ψ' - θ (k+1) = (ψ' - θ k) - (θ (k+1) - θ k) := by ring
    rw [eA] at hf
    rcases eq_or_lt_of_le hγπ with hγeq | hγlt
    · rw [hγeq, sin_pi, sin_sub_pi] at hf
      have hsδ : sin (ψ' - θ k) ≤ 0 := by nlinarith
      have hδz : ψ' - θ k = 0 := by
        by_contra hne
        have : 0 < sin (ψ' - θ k) :=
          sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hδ0 (Ne.symm hne)) (by linarith)
        linarith
      apply mem_tri _ _ _ r 0 hr.le le_rfl (by linarith)
      rw [hψ, show ψ' = θ k by linarith]; simp
    · have hs : 0 < sin (θ (k+1) - θ k) := sin_pos_of_pos_of_lt_pi (by linarith) hγlt
      have ha : 0 ≤ r * sin ((θ (k+1) - θ k) - (ψ' - θ k)) / sin (θ (k+1) - θ k) :=
        div_nonneg (mul_nonneg hr.le (sinA _ (by linarith) (by linarith))) hs.le
      have hb : 0 ≤ r * sin (ψ' - θ k) / sin (θ (k+1) - θ k) :=
        div_nonneg (mul_nonneg hr.le (sinA _ hδ0 (by linarith))) hs.le
      apply mem_tri _ _ _ _ _ ha hb
      · rw [← add_div, div_le_one hs]
        rw [show (ψ' - θ k) - (θ (k+1) - θ k) = -((θ (k+1) - θ k) - (ψ' - θ k)) by ring,
          sin_neg] at hf
        nlinarith
      · rw [hψ]
        have := rep_identity (θ k) (θ (k+1) - θ k) (ψ' - θ k) r hs.ne'
        rw [show θ k + (ψ' - θ k) = ψ' by ring, show θ k + (θ (k+1) - θ k) = θ (k+1) by ring] at this
        exact this
  · push Not at hγπ
    have hcc : cc θ k = 0 := if_neg (not_le.mpr hγπ)
    obtain ⟨d1, d2⟩ := hp3 k hkn hγπ
    rw [hψ, dt_smul, dt_ex] at d1 d2
    have s1 : sin (ψ' - θ k) ≤ 0 := by
      by_contra hc; push Not at hc; have := mul_pos hr hc; linarith
    have s2 : 0 ≤ sin (ψ' - θ (k+1)) := by
      by_contra hc; push Not at hc; have := mul_neg_of_pos_of_neg hr hc; linarith
    have hγ2 := hnd k hkn
    have hδz : ψ' - θ k = 0 := by
      by_contra hne
      have hδpos : 0 < ψ' - θ k := lt_of_le_of_ne hδ0 (Ne.symm hne)
      have hπδ : π ≤ ψ' - θ k := by
        by_contra hc; push Not at hc
        have := sin_pos_of_pos_of_lt_pi hδpos hc; linarith
      have : ψ' - θ (k+1) ≤ -π := by
        by_contra hc; push Not at hc
        have := sin_neg_of_neg_of_neg_pi_lt (by linarith : ψ' - θ (k+1) < 0) hc; linarith
      linarith
    rw [hcc]
    apply mem_tri _ _ _ r 0 hr.le le_rfl (by linarith)
    rw [hψ, show ψ' = θ k by linarith]; simp

end W3031

namespace W3031
open Real
lemma sin_alpha_pos' (n : ℕ) (hn : 3 ≤ n) : 0 < sin (2 * π / n) := by
  have hpi := Real.pi_pos
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith
end W3031

namespace W3031
open Real

noncomputable def gfun (γ : ℝ) : ℝ := if γ ≤ π then sin γ else 0

lemma gfun_nonneg {γ : ℝ} (h : 0 ≤ γ) : 0 ≤ gfun γ := by
  unfold gfun; split_ifs with h1
  · exact sinA _ h h1
  · exact le_rfl

lemma sum_bound (n : ℕ) (hn : 3 ≤ n) (γ : ℕ → ℝ) (hγ : ∀ k ∈ range n, 0 ≤ γ k)
    (hs : ∑ k ∈ range n, γ k = 2 * π) : ∑ k ∈ range n, gfun (γ k) ≤ n * sin (2 * π / n) := by
  have hpi := Real.pi_pos
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  by_cases hall : ∀ k ∈ range n, γ k ≤ π
  · have e : ∑ k ∈ range n, gfun (γ k) = ∑ k ∈ range n, sin (γ k) :=
      Finset.sum_congr rfl (fun k hk => if_pos (hall k hk))
    rw [e]
    have J := (strictConcaveOn_sin_Icc.concaveOn).le_map_sum (t := range n)
      (w := fun _ => 1 / (n:ℝ)) (p := γ)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp)
      (fun k hk => ⟨hγ k hk, hall k hk⟩)
    simp only [smul_eq_mul] at J
    rw [← Finset.mul_sum, ← Finset.mul_sum, hs] at J
    have e2 : 1 / (n:ℝ) * (2 * π) = 2 * π / n := by field_simp
    rw [e2] at J
    have := mul_le_mul_of_nonneg_left J hn0.le
    rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul] at this
    exact this
  · push Not at hall
    obtain ⟨b, hb, hbig⟩ := hall
    have hgb : gfun (γ b) = 0 := if_neg (not_le.mpr hbig)
    rw [← Finset.sum_erase (range n) hgb]
    have hrest : ∑ k ∈ (range n).erase b, γ k = 2 * π - γ b := by
      rw [← Finset.sum_erase_add _ _ hb] at hs; linarith
    have hle : ∀ k ∈ (range n).erase b, gfun (γ k) ≤ γ k ∧ gfun (γ k) ≤ 1 := by
      intro k hk
      have hk0 := hγ k (Finset.mem_of_mem_erase hk)
      unfold gfun; split_ifs
      · exact ⟨Real.sin_le hk0, Real.sin_le_one _⟩
      · exact ⟨hk0, zero_le_one⟩
    rcases eq_or_lt_of_le hn with h3 | h4
    · subst h3
      have h1 : ∑ k ∈ (range 3).erase b, gfun (γ k) ≤ ∑ k ∈ (range 3).erase b, (1:ℝ) :=
        Finset.sum_le_sum (fun k hk => (hle k hk).2)
      rw [Finset.sum_const, Finset.card_erase_of_mem hb, Finset.card_range] at h1
      norm_num at h1
      have hsin : sin (2 * π / 3) = √3 / 2 := by
        rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
      push_cast; rw [hsin]
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    · have h1 : ∑ k ∈ (range n).erase b, gfun (γ k) ≤ ∑ k ∈ (range n).erase b, γ k :=
        Finset.sum_le_sum (fun k hk => (hle k hk).1)
      rw [hrest] at h1
      have hn4 : (4:ℝ) ≤ n := by exact_mod_cast h4
      have hx : 2 * π / n ≤ π / 2 := by
        rw [div_le_div_iff₀ hn0 two_pos]; nlinarith
      have hj := Real.mul_le_sin (x := 2 * π / n) (by positivity) hx
      have e3 : 2 / π * (2 * π / n) = 4 / n := by field_simp; ring
      rw [e3] at hj
      have : (4:ℝ) ≤ n * sin (2 * π / n) := by
        have := mul_le_mul_of_nonneg_left hj hn0.le
        rwa [mul_div_cancel₀ _ hn0.ne'] at this
      linarith [Real.pi_le_four]

lemma det_cc (θ : ℕ → ℝ) (k : ℕ) (h0 : θ k ≤ θ (k+1)) :
    |ex (θ k) 0 * cc θ k 1 - cc θ k 0 * ex (θ k) 1| = gfun (θ (k+1) - θ k) := by
  unfold cc gfun; split_ifs with h
  · rw [ex0, ex1, ex0, ex1]
    rw [show cos (θ k) * sin (θ (k+1)) - cos (θ (k+1)) * sin (θ k) = sin (θ (k+1) - θ k) by
      rw [sin_sub]; ring]
    exact abs_of_nonneg (sinA _ (by linarith) h)
  · simp

theorem disc_bound (n : ℕ) (hn : 3 ≤ n) (v : Fin n → Pl) (hv : ∀ i, ‖v i‖ ≤ 1) :
    volume.real (convexHull ℝ (Set.range v)) ≤ n / 2 * sin (2 * π / n) := by
  have hpi := Real.pi_pos
  choose φ hφ1 hφ2 hφ3 using fun i => polar (v i)
  have hmono := Tuple.monotone_sort φ
  have hn0 : 0 < n := by omega
  set σ := Tuple.sort φ with hσ
  set θ : ℕ → ℝ := fun k => if h : k < n then φ (σ ⟨k, h⟩) else φ (σ ⟨0, hn0⟩) + 2 * π with hθ
  set ρ : ℕ → ℝ := fun k => if h : k < n then ‖v (σ ⟨k, h⟩)‖ else 0 with hρ
  have hθlt : ∀ k (h : k < n), θ k = φ (σ ⟨k, h⟩) := fun k h => dif_pos h
  have hθn : θ n = θ 0 + 2 * π := by
    rw [hθlt 0 hn0]; exact dif_neg (lt_irrefl n)
  have hρi : ∀ i : Fin n, ρ i = ‖v (σ i)‖ := by
    intro i; show (if h : (i:ℕ) < n then ‖v (σ ⟨i, h⟩)‖ else 0) = _; rw [dif_pos i.2]
  have hθi : ∀ i : Fin n, θ i = φ (σ i) := by
    intro i; rw [hθlt i i.2]
  have hS : Srt n θ := by
    refine ⟨hn, ?_, hθn⟩
    intro i j hij hj
    rcases eq_or_lt_of_le hj with rfl | hjn
    · rw [hθn]
      rcases eq_or_lt_of_le (hij) with rfl | hin
      · rw [hθn]
      · rw [hθlt i hin, hθlt 0 hn0]
        linarith [hφ2 (σ ⟨i, hin⟩), hφ1 (σ ⟨0, hn0⟩)]
    · rw [hθlt i (by omega), hθlt j hjn]
      exact hmono (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, hjn⟩ from Fin.mk_le_mk.mpr hij)
  have hw : Set.range v = Set.range (fun i : Fin n => ρ i • ex (θ i)) := by
    have e : (fun i : Fin n => ρ i • ex (θ i)) = v ∘ σ := by
      funext i; rw [hρi, hθi]; exact (hφ3 (σ i)).symm
    rw [e, σ.surjective.range_comp]
  have hρ01 : ∀ i : Fin n, 0 ≤ ρ i ∧ ρ i ≤ 1 := fun i => by
    rw [hρi]; exact ⟨norm_nonneg _, hv _⟩
  have hsub : convexHull ℝ (Set.range v) ⊆ ⋃ k ∈ range n, tri (ex (θ k)) (cc θ k) := by
    rw [hw]
    by_cases hdeg : θ 0 < θ (n - 1)
    · have hnd : ∀ k < n, θ (k+1) - θ k < 2 * π := by
        intro k hk
        rcases Nat.lt_or_ge (k+1) n with h1 | h1
        · rw [hθlt k hk, hθlt (k+1) h1]
          linarith [hφ1 (σ ⟨k, hk⟩), hφ2 (σ ⟨k+1, h1⟩)]
        · have hk' : k = n - 1 := by omega
          rw [hk', show n - 1 + 1 = n by omega, hθn]; linarith
      intro p hp
      have hQ : p ∈ Qs n θ := convexHull_min (by
        rintro _ ⟨i, rfl⟩
        exact pt_Q hS i.2 (hρ01 i).1 (hρ01 i).2) (Qs_convex n θ) hp
      obtain ⟨k, hk, hpk⟩ := Q_sub hS hnd hQ
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hpk⟩
    · have hall : ∀ i < n, θ i = θ 0 := by
        intro i hi
        have a1 := hS.mono 0 i (Nat.zero_le _) hi.le
        have a2 := hS.mono i (n-1) (by omega) (by omega)
        push Not at hdeg; linarith
      intro p hp
      have : p ∈ tri (ex (θ 0)) (cc θ 0) := convexHull_min (by
        rintro _ ⟨i, rfl⟩
        show ρ i • ex (θ i) ∈ _
        rw [hall i i.2]
        exact mem_tri _ _ _ (ρ i) 0 (hρ01 i).1 le_rfl (by linarith [(hρ01 i).2]) (by simp))
        (tri_convex _ _) hp
      exact Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hn0, this⟩
  have hgap : ∀ k ∈ range n, 0 ≤ θ (k+1) - θ k := by
    intro k hk
    have := hS.mono k (k+1) (by omega) (by have := Finset.mem_range.mp hk; omega)
    linarith
  have hsum : ∑ k ∈ range n, (θ (k+1) - θ k) = 2 * π := by
    rw [Finset.sum_range_sub, hθn]; ring
  have hnn : 0 ≤ (n:ℝ) / 2 * sin (2 * π / n) := by
    have := sin_alpha_pos' n hn
    positivity
  have hvol : volume (convexHull ℝ (Set.range v)) ≤ ENNReal.ofReal (n / 2 * sin (2 * π / n)) := by
    calc volume (convexHull ℝ (Set.range v))
        ≤ volume (⋃ k ∈ range n, tri (ex (θ k)) (cc θ k)) := measure_mono hsub
      _ ≤ ∑ k ∈ range n, volume (tri (ex (θ k)) (cc θ k)) := measure_biUnion_finset_le _ _
      _ = ∑ k ∈ range n, ENNReal.ofReal (gfun (θ (k+1) - θ k) / 2) := by
          apply Finset.sum_congr rfl; intro k hk
          rw [vol_tri, det_cc θ k (by linarith [hgap k hk])]
      _ = ENNReal.ofReal (∑ k ∈ range n, gfun (θ (k+1) - θ k) / 2) :=
          (ENNReal.ofReal_sum_of_nonneg (fun k hk => by
            have := gfun_nonneg (hgap k hk); positivity)).symm
      _ ≤ ENNReal.ofReal (n / 2 * sin (2 * π / n)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.sum_div]
          have := sum_bound n hn (fun k => θ (k+1) - θ k) hgap hsum
          linarith
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hnn hvol

end W3031

namespace W3031
open Real

variable {C : Set Pl} {R : ℝ}

/-- the diagonal linear equivalence -/
noncomputable def diagL (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Pl ≃ₗ[ℝ] Pl where
  toFun x := !₂[a * x 0, b * x 1]
  invFun x := !₂[x 0 / a, x 1 / b]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp <;> field_simp
  right_inv x := by ext i; fin_cases i <;> simp <;> field_simp

lemma diagL_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (x : Pl) :
    diagL a b ha hb x = !₂[a * x 0, b * x 1] := rfl

lemma pl_eta (p : Pl) : p = !₂[p 0, p 1] := by ext i; fin_cases i <;> simp


lemma Nm.Y_eq_sin (h : Nm C R) (n : ℕ) (hn : 3 ≤ n)
    (heq : 2 * π * OMA.S_mo_491140.maximalArea C n ≤ n * sin (2 * π / n) * volume.real C) :
    ∃ b : ℝ, ∀ t, Y C R t = b * sin t := by
  have hpi := Real.pi_pos
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hα0 : 0 < 2 * π / n := by positivity
  have hαπ : 2 * π / n < π := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  obtain ⟨a0, a1, b1, hY⟩ := trig_form (Y C R) (2 * π / n) hα0 hαπ h.Y_cont Y_periodic
    (fun t ht => h.Y_deriv n hn heq t ht)
  have e0 : Y C R 0 = 0 := by
    simp only [Y, Real.sin_zero, le_refl, if_true, Real.cos_zero, mul_one]
    exact (h.yp_end (Or.inl rfl)).1
  have eπ : Y C R π = 0 := by
    simp only [Y, Real.sin_pi, le_refl, if_true, Real.cos_pi, mul_neg_one]
    exact (h.yp_end (Or.inr rfl)).1
  rw [hY] at e0 eπ
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at e0 eπ
  have ha0 : a0 = 0 := by linarith
  have ha1 : a1 = 0 := by linarith
  refine ⟨b1, fun t => ?_⟩
  rw [hY, ha0, ha1]; ring

lemma Nm.yp_formula (h : Nm C R) (b : ℝ) (hb : ∀ t, Y C R t = b * sin t) {x : ℝ}
    (hx : x ∈ Icc (-R) R) :
    yp C x = b * √(1 - (x / R) ^ 2) ∧ ym C x = -(b * √(1 - (x / R) ^ 2)) := by
  have hR := h.pos
  have h1 : -1 ≤ x / R := by rw [le_div_iff₀ hR]; linarith [hx.1]
  have h2 : x / R ≤ 1 := by rw [div_le_iff₀ hR]; linarith [hx.2]
  set t := arccos (x / R) with ht
  have hct : R * cos t = x := by rw [ht, Real.cos_arccos h1 h2]; field_simp
  have hst : sin t = √(1 - (x / R) ^ 2) := Real.sin_arccos _
  have hs0 : 0 ≤ sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  constructor
  · have := hb t
    simp only [Y, if_pos hs0, hct] at this
    rw [this, hst]
  · have := hb (-t)
    rcases eq_or_lt_of_le hs0 with hz | hpos
    · have hend := h.sin_zero_end hz.symm
      rw [hct] at hend
      rw [(h.yp_end hend).2, ← hst, ← hz]; simp
    · have hneg : ¬ (0 ≤ -sin t) := by intro hc; linarith
      simp only [Y, Real.cos_neg, hct, Real.sin_neg] at this
      rw [if_neg hneg] at this
      rw [this, hst]; ring

lemma Nm.isEllipse_of_eq (h : Nm C R) (n : ℕ) (hn : 3 ≤ n) (hv : volume.real C = 1)
    (heq : 2 * π * OMA.S_mo_491140.maximalArea C n ≤ n * sin (2 * π / n) * volume.real C) :
    OMA.S_mo_491140.IsEllipse C := by
  have hR := h.pos
  obtain ⟨b, hb⟩ := h.Y_eq_sin n hn heq
  have hf := fun x (hx : x ∈ Icc (-R) R) => h.yp_formula b hb hx
  have h0I : (0:ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hb0 : 0 ≤ b := by
    have e := (hf 0 h0I).1
    have h0 := h.yp_nonneg h0I
    simp at e; linarith
  have hbpos : 0 < b := by
    rcases eq_or_lt_of_le hb0 with hz | hp
    · exfalso
      rw [h.vreal] at hv
      have : ∫ x in (-R)..R, (yp C x - ym C x) = ∫ x in (-R)..R, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have := hf x hx
        simp only
        rw [this.1, this.2, ← hz]; simp
      rw [this] at hv; simp at hv
    · exact hp
  refine ⟨0, diagL R b hR.ne' hbpos.ne', ?_⟩
  ext p
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, zero_add]
  constructor
  · intro hp
    have hpC : (!₂[p 0, p 1] : Pl) ∈ C := by rw [← pl_eta]; exact hp
    obtain ⟨hx1, hx2⟩ := h.x_bounds hpC
    have hxI : p 0 ∈ Icc (-R) R := ⟨hx1, hx2⟩
    have hm := (h.mem_fib_iff hxI).mp hpC
    rw [(hf _ hxI).1, (hf _ hxI).2] at hm
    set u := p 0 / R with hu
    set w := p 1 / b with hw
    have hu1 : u ^ 2 ≤ 1 := by
      have : -1 ≤ u := by rw [hu, le_div_iff₀ hR]; linarith
      have : u ≤ 1 := by rw [hu, div_le_iff₀ hR]; linarith
      nlinarith
    set s := √(1 - u ^ 2) with hs
    have hs2 : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hp1 : p 1 = b * w := by rw [hw]; field_simp
    rw [hp1] at hm
    have hw1 : w ≤ s := by
      by_contra hc; push Not at hc; nlinarith [hm.2]
    have hw2 : -s ≤ w := by
      by_contra hc; push Not at hc; nlinarith [hm.1]
    refine ⟨!₂[u, w], ?_, ?_⟩
    · have hn2 := norm_sq_pl (!₂[u, w] : Pl)
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hn2
      have : (!₂[u, w] : Pl) 0 = u := by simp
      have hwsq : w ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith [norm_nonneg (!₂[u, w] : Pl)]
    · rw [diagL_apply]; ext i; fin_cases i
      · simp [hu]; field_simp
      · simp [hp1]
  · rintro ⟨x, hx, rfl⟩
    rw [diagL_apply]
    have hn2 := norm_sq_pl x
    have hx2 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      rw [← hn2]; nlinarith [norm_nonneg x]
    have hxI : R * x 0 ∈ Icc (-R) R := by
      have : x 0 ^ 2 ≤ 1 := by nlinarith
      have : -1 ≤ x 0 := by nlinarith
      have : x 0 ≤ 1 := by nlinarith
      constructor <;> nlinarith
    show b * x 1 ∈ fib C (R * x 0)
    rw [h.mem_fib_iff hxI, (hf _ hxI).1, (hf _ hxI).2]
    have e : R * x 0 / R = x 0 := by field_simp
    rw [e]
    set s := √(1 - x 0 ^ 2) with hs
    have hs2 : s ^ 2 = 1 - x 0 ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have : |x 1| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs, hs]; exact Real.sqrt_le_sqrt (by linarith)
    have a1 := abs_le.mp this
    constructor <;> nlinarith [a1.1, a1.2]

end W3031

namespace W3031
open Real

noncomputable def aff (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) : Pl → Pl := fun x => p + L x

noncomputable def affA (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) : Pl →ᵃ[ℝ] Pl where
  toFun := aff p L
  linear := (L : Pl →ₗ[ℝ] Pl)
  map_vadd' x v := by
    simp only [aff, vadd_eq_add, LinearEquiv.coe_coe, map_add]; abel

lemma affA_coe (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) : ⇑(affA p L) = aff p L := rfl

lemma aff_cont (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) : Continuous (aff p L) := by
  have : Continuous (L : Pl → Pl) := L.toLinearMap.continuous_of_finiteDimensional
  unfold aff; fun_prop

lemma vol_aff (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) (S : Set Pl) :
    volume (aff p L '' S) = ENNReal.ofReal |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| * volume S := by
  have e : aff p L '' S = (fun x => p + x) '' ((L : Pl →ₗ[ℝ] Pl) '' S) := by
    rw [Set.image_image]; rfl
  rw [e, Set.image_add_left, measure_preimage_add, MeasureTheory.Measure.addHaar_image_linearMap]

lemma vr_aff (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) (S : Set Pl) :
    volume.real (aff p L '' S) = |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| * volume.real S := by
  rw [measureReal_def, measureReal_def, vol_aff, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

lemma hull_aff (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) (S : Set Pl) :
    convexHull ℝ (aff p L '' S) = aff p L '' convexHull ℝ S := by
  rw [← affA_coe, AffineMap.image_convexHull]

open Pointwise in
lemma maxA_aff (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) (C : Set Pl) (n : ℕ) :
    OMA.S_mo_491140.maximalArea (aff p L '' C) n =
      |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| * OMA.S_mo_491140.maximalArea C n := by
  unfold OMA.S_mo_491140.maximalArea
  have hset : {a : ℝ | ∃ w : Fin n → Pl, (∀ i, w i ∈ aff p L '' C) ∧
      a = volume.real (convexHull ℝ (Set.range w))} =
      |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| • {a : ℝ | ∃ v : Fin n → Pl, (∀ i, v i ∈ C) ∧
      a = volume.real (convexHull ℝ (Set.range v))} := by
    ext a; constructor
    · rintro ⟨w, hw, rfl⟩
      choose v hvC hvw using hw
      refine ⟨volume.real (convexHull ℝ (Set.range v)), ⟨v, hvC, rfl⟩, ?_⟩
      have : Set.range w = aff p L '' Set.range v := by
        rw [← Set.range_comp]; congr 1; funext i; exact (hvw i).symm
      rw [this, hull_aff, vr_aff]; rfl
    · rintro ⟨b, ⟨v, hvC, rfl⟩, rfl⟩
      refine ⟨aff p L ∘ v, fun i => ⟨v i, hvC i, rfl⟩, ?_⟩
      rw [Set.range_comp, hull_aff, vr_aff]; rfl
  rw [hset, Real.sSup_smul_of_nonneg (abs_nonneg _), smul_eq_mul]

lemma isEllipse_aff (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) (C : Set Pl) (h : OMA.S_mo_491140.IsEllipse C) :
    OMA.S_mo_491140.IsEllipse (aff p L '' C) := by
  obtain ⟨q, M, hC⟩ := h
  refine ⟨p + L q, M.trans L, ?_⟩
  rw [hC, Set.image_image]
  congr 1; funext x
  simp only [aff, LinearEquiv.trans_apply, map_add]; abel

lemma aff_inv (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) (C : Set Pl) :
    aff (-(L.symm p)) L.symm '' (aff p L '' C) = C := by
  rw [Set.image_image]
  have : (fun x => aff (-(L.symm p)) L.symm (aff p L x)) = id := by
    funext x; simp only [aff, map_add, LinearEquiv.symm_apply_apply, id]; abel
  rw [this, Set.image_id]

lemma isEllipse_aff_iff (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) (C : Set Pl) :
    OMA.S_mo_491140.IsEllipse (aff p L '' C) ↔ OMA.S_mo_491140.IsEllipse C := by
  constructor
  · intro h
    have := isEllipse_aff (-(L.symm p)) L.symm _ h
    rwa [aff_inv] at this
  · exact isEllipse_aff p L C

lemma wlog_normal (C : Set Pl) (hc : IsCompact C) (hcv : Convex ℝ C) (hv : volume C = 1) :
    ∃ (p : Pl) (L : Pl ≃ₗ[ℝ] Pl) (R : ℝ), |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| = 1 ∧
      Nm (aff p L '' C) R := by
  have hne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hv; exact zero_ne_one hv
  obtain ⟨⟨A, B⟩, hAB, hmax⟩ := (hc.prod hc).exists_isMaxOn (hne.prod hne)
    (continuous_dist.continuousOn)
  have hA : A ∈ C := hAB.1
  have hB : B ∈ C := hAB.2
  have hdiam : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist A B :=
    fun x hx y hy => isMaxOn_iff.mp hmax (x, y) (Set.mk_mem_prod hx hy)
  have hD : 0 < dist A B := by
    by_contra h0; push Not at h0
    have hsub : C ⊆ {A} := by
      intro x hx
      have h1 := hdiam x hx A hA
      have : dist x A = 0 := le_antisymm (h1.trans h0) dist_nonneg
      exact dist_eq_zero.mp this
    have := measure_mono (μ := volume) hsub
    rw [hv, measure_singleton] at this
    exact absurd this (by norm_num)
  set D := dist A B with hDdef
  set w : Pl := !₂[D, 0] with hwdef
  have hnw : ‖w‖ = D := by
    have := norm_sq_pl w
    have e : ‖w‖ ^ 2 = D ^ 2 := by rw [this]; simp [hwdef]
    nlinarith [norm_nonneg w]
  have hw : ‖B - A‖ = ‖w‖ := by rw [hnw, hDdef, dist_comm, dist_eq_norm]
  set K : Submodule ℝ Pl := (ℝ ∙ ((B - A) - w))ᗮ with hK
  have hQ : K.reflection (B - A) = w := Submodule.reflection_sub hw
  set M : Pl := (1/2 : ℝ) • (A + B) with hM
  refine ⟨-(K.reflection M), K.reflection.toLinearEquiv, D / 2, ?_, ?_⟩
  · have := Submodule.det_reflection K
    rw [show ((K.reflection.toLinearEquiv : Pl ≃ₗ[ℝ] Pl) : Pl →ₗ[ℝ] Pl) =
      K.reflection.toLinearMap from rfl, this, abs_pow, abs_neg, abs_one, one_pow]
  · have hmap : ∀ x, aff (-(K.reflection M)) K.reflection.toLinearEquiv x = K.reflection (x - M) := by
      intro x; simp only [aff, LinearIsometryEquiv.coe_toLinearEquiv, map_sub]; abel
    refine ⟨by linarith, hc.image (aff_cont _ _), hcv.affine_image (affA _ _), ?_, ?_, ?_⟩
    · refine ⟨A, hA, ?_⟩
      rw [hmap]
      have : A - M = (-(1/2:ℝ)) • (B - A) := by rw [hM]; module
      rw [this, map_smul, hQ, hwdef]
      apply pl_ext <;> simp; ring
    · refine ⟨B, hB, ?_⟩
      rw [hmap]
      have : B - M = (1/2:ℝ) • (B - A) := by rw [hM]; module
      rw [this, map_smul, hQ, hwdef]
      apply pl_ext <;> simp; ring
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hmap, hmap, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map,
        show x - M - (y - M) = x - y by abel, ← dist_eq_norm]
      linarith [hdiam x hx y hy]

end W3031

namespace W3031
open Real

lemma ellipse_le (n : ℕ) (hn : 3 ≤ n) (C : Set Pl) (hE : OMA.S_mo_491140.IsEllipse C)
    (hv : volume C = 1) : OMA.S_mo_491140.maximalArea C n ≤ OMA.S_mo_491140.regularArea n := by
  have hpi := Real.pi_pos
  obtain ⟨p, L, hC⟩ := hE
  have hC' : C = aff p L '' Metric.closedBall 0 1 := hC
  rw [hC'] at hv ⊢
  rw [vol_aff, EuclideanSpace.volume_closedBall_fin_two] at hv
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at hv
  rw [← ENNReal.ofReal_mul (abs_nonneg _)] at hv
  have hdet : |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| * π = 1 := by
    have := congrArg ENNReal.toReal hv
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
  rw [maxA_aff]
  have hMB : OMA.S_mo_491140.maximalArea (Metric.closedBall 0 1) n ≤ n / 2 * sin (2 * π / n) := by
    apply csSup_le
    · exact ⟨_, fun _ => 0, fun _ => by simp, rfl⟩
    · rintro a ⟨v, hvB, rfl⟩
      exact disc_bound n hn v (fun i => by simpa using hvB i)
  have hd0 : 0 ≤ |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| := abs_nonneg _
  calc |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| * OMA.S_mo_491140.maximalArea (Metric.closedBall 0 1) n
      ≤ |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| * (n / 2 * sin (2 * π / n)) :=
        mul_le_mul_of_nonneg_left hMB hd0
    _ = OMA.S_mo_491140.regularArea n := by
      unfold OMA.S_mo_491140.regularArea
      have : |LinearMap.det (L : Pl →ₗ[ℝ] Pl)| = 1 / π := by
        field_simp; linarith
      rw [this]; field_simp

theorem main_proof : ∀ (n : ℕ) (C : Set OMA.S_mo_491140.Plane), 3 ≤ n → IsCompact C →
    Convex ℝ C → volume C = 1 →
      OMA.S_mo_491140.regularArea n ≤ OMA.S_mo_491140.maximalArea C n ∧
      (OMA.S_mo_491140.maximalArea C n = OMA.S_mo_491140.regularArea n ↔
        OMA.S_mo_491140.IsEllipse C) := by
  intro n C hn hc hcv hv
  have hpi := Real.pi_pos
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨p, L, R, hdet, hNm⟩ := wlog_normal C hc hcv hv
  have hv' : volume (aff p L '' C) = 1 := by
    rw [vol_aff, hdet, ENNReal.ofReal_one, one_mul, hv]
  have hvr' : volume.real (aff p L '' C) = 1 := by
    rw [measureReal_def, hv', ENNReal.toReal_one]
  have hM : OMA.S_mo_491140.maximalArea (aff p L '' C) n = OMA.S_mo_491140.maximalArea C n := by
    rw [maxA_aff, hdet, one_mul]
  have hineq := hNm.ineq n hn
  rw [hvr', mul_one, hM] at hineq
  have hreg : OMA.S_mo_491140.regularArea n ≤ OMA.S_mo_491140.maximalArea C n := by
    unfold OMA.S_mo_491140.regularArea
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [hineq, mul_comm (2 * π) (OMA.S_mo_491140.maximalArea C n)]
  refine ⟨hreg, fun heq => ?_, fun hE => le_antisymm (ellipse_le n hn C hE hv) hreg⟩
  rw [← isEllipse_aff_iff p L C]
  apply hNm.isEllipse_of_eq n hn hvr'
  rw [hvr', mul_one, hM, heq]
  unfold OMA.S_mo_491140.regularArea
  apply le_of_eq
  field_simp

end W3031

theorem OMA.solution : type_of% @OMA.S_mo_491140.main := W3031.main_proof
