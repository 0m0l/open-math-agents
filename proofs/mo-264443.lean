import OMAStatements.S_mo_264443
import Mathlib

-- ID: mo-264443
-- UTC: 2026-12-23T06:44:47Z
-- Source: fc6c0043ac3d7d035704d13aa07a3c9532f38b10
-- Main: a31c7011208a7f30ca4745b738429be97fb83a18
-- Model: GPT-6

open Polynomial Polynomial.Chebyshev OMA.S_mo_264443

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_264443.main := by
  intro n hn
  let p : ℝ[X] := C (2 ^ (n-1)) * X ^ n - T ℝ n
  have hp : p.natDegree < n := by
    have hu : p.natDegree ≤ n := by
      apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
    have hz : p.coeff n = 0 := by
      have hh : (T ℝ n).coeff n = 2 ^ (n-1) := by
        trans (T ℝ n).leadingCoeff
        · simp [leadingCoeff]
        · simp
      rw [coeff_sub, coeff_C_mul, coeff_X_pow, hh]
      simp
    by_contra! h
    have he := le_antisymm hu h
    have : p.leadingCoeff = 0 := by rwa [leadingCoeff, he]
    simp [leadingCoeff_eq_zero.mp this] at he
    omega
  let f₀ : Point → ℝ := fun w => p.eval w.1
  have hf₀ : f₀ ∈ lower n := by
    apply Submodule.subset_span
    exact ⟨p, 0, 0, by simpa, by simp [f₀]⟩
  have he₀ : ∀ w, residual n f₀ w = zonal n w := by
    intro w
    simp [OMA.S_mo_264443.residual, f₀, p, zonal]
  have hb : ∀ w ∈ sphere, |zonal n w| ≤ 1 := by
    rintro ⟨x,y,z⟩ hw
    change x^2 + y^2 + z^2 = 1 at hw
    apply abs_eval_T_real_le_one
    change |x| ≤ 1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg y, sq_nonneg z]
  -- A polynomial of degree at most n is determined by the n+1 nodes.
  have unique (q : ℝ[X]) (hd : q.natDegree ≤ n)
      (hz : ∀ i ≤ n, q.eval (node n i) = 0) : q = 0 := by
    apply eq_of_degrees_lt_of_eval_finset_eq ((Finset.range (n+1)).image (node n))
    · apply lt_of_le_of_lt (degree_le_of_natDegree_le hd)
      rw [Nat.cast_lt, Finset.card_image_of_injOn (strictAntiOn_node n).injOn,
        Finset.card_range]
      omega
    · simp
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      rw [eval_zero, hz i (Finset.mem_range_succ_iff.mp hi)]
  -- Alternating weak signs force every summand of the leading coefficient to vanish.
  have alt (q : ℝ[X]) (hd : q.natDegree < n)
      (hs : ∀ i ≤ n, 0 ≤ (-1 : ℝ)^i * q.eval (node n i)) : q = 0 := by
    let s := Finset.range (n+1)
    let d := fun i => ∏ j ∈ s.erase i, (node n i - node n j)
    have hpos (i) (hi : i ∈ s) : 0 < (-1 : ℝ)^i * d i :=
      zero_lt_prod_node_sub_node (Finset.mem_range_succ_iff.mp hi)
    have hdeg : q.degree < (s.card : WithBot ℕ) := by
      apply lt_of_le_of_lt (degree_le_of_natDegree_le hd.le)
      rw [Nat.cast_lt]
      simp [s]
    have he := Lagrange.coeff_eq_sum (strictAntiOn_node n).injOn hdeg
    have hsum : ∑ i ∈ s, q.eval (node n i) / d i = 0 := by
      refine he.symm.trans ?_
      simpa [s] using (show q.coeff (s.card - 1) = 0 from
        coeff_eq_zero_of_natDegree_lt (by simpa [s]))
    have hge (i) (hi : i ∈ s) : 0 ≤ q.eval (node n i) / d i := by
      rw [← mul_div_mul_left _ _ (show (-1 : ℝ)^i ≠ 0 by simp)]
      exact div_nonneg (hs i (Finset.mem_range_succ_iff.mp hi)) (hpos i hi).le
    apply unique q hd.le
    intro i hi
    have hm : i ∈ s := Finset.mem_range_succ_iff.mpr hi
    exact (div_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum i hm)).resolve_right
      (right_ne_zero_of_mul (hpos i hm).ne')
  -- Even and odd parts along a meridian. Multiplying the difference by t
  -- avoids division at the poles and raises its degree by at most one.
  have parts (u v : ℝ) (g : Point → ℝ) (hg : g ∈ lower n) :
      ∃ A B : ℝ[X], A.natDegree < n ∧ B.natDegree ≤ n ∧
        ∀ x t : ℝ, t^2 = 1 - x^2 →
          A.eval x = g (x,t*u,t*v) + g (x,(-t)*u,(-t)*v) ∧
          B.eval x = t * (g (x,t*u,t*v) - g (x,(-t)*u,(-t)*v)) := by
    unfold lower at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q,b,c,hd,hq⟩ := hg
      let F : ℕ → ℝ[X] := fun k => C (2 * u^b * v^c) * (q * (1-X^2)^k)
      have deg (k) : (F k).natDegree ≤ q.natDegree + k*2 := by
        apply (natDegree_C_mul_le _ _).trans
        apply natDegree_mul_le.trans
        apply Nat.add_le_add_left
        apply natDegree_pow_le.trans
        apply Nat.mul_le_mul_left
        exact (natDegree_sub_le _ _).trans (by simp)
      have val (x t : ℝ) :
          g (x,t*u,t*v) = q.eval x * u^b * v^c * t^(b+c) := by
        rw [hq]
        simp only [mul_pow, pow_add]
        ring
      rcases Nat.even_or_odd (b+c) with ⟨k,hk⟩ | ⟨k,hk⟩
      · refine ⟨F k, 0, (deg k).trans_lt (by omega), by simp, ?_⟩
        intro x t ht
        rw [val, val, hk, ← two_mul, pow_mul, pow_mul, neg_sq, ht]
        simp [F]
        ring
      · refine ⟨0, F (k+1), by simpa, (deg _).trans (by omega), ?_⟩
        intro x t ht
        rw [val, val, hk, pow_succ, pow_succ (-t), pow_mul, pow_mul (-t), neg_sq]
        simp only [F, eval_zero, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, ← ht,
          pow_succ (t^2)]
        constructor <;> ring
    | zero =>
      exact ⟨0,0,by simpa,by simp,by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨A,B,ha,hb,h⟩ := hf
      obtain ⟨D,E,hd,he,j⟩ := hg
      refine ⟨A+D,B+E,(natDegree_add_le _ _).trans_lt (max_lt ha hd),
        (natDegree_add_le _ _).trans (max_le hb he), ?_⟩
      intro x t ht
      simp only [eval_add, (h x t ht).1, (h x t ht).2, (j x t ht).1, (j x t ht).2,
        Pi.add_apply]
      constructor <;> ring
    | smul a f _ hf =>
      obtain ⟨A,B,ha,hb,h⟩ := hf
      refine ⟨C a * A,C a * B,(natDegree_C_mul_le _ _).trans_lt ha,
        (natDegree_C_mul_le _ _).trans hb, ?_⟩
      intro x t ht
      simp only [eval_mul, eval_C, (h x t ht).1, (h x t ht).2, Pi.smul_apply, smul_eq_mul]
      constructor <;> ring
  have rigid (f : Point → ℝ) (hf : f ∈ lower n)
      (bound : ∀ w ∈ latitudes n, |residual n f w| ≤ 1) :
      ∀ w ∈ sphere, residual n f w = zonal n w := by
    let g := f - f₀
    have hg : g ∈ lower n := (lower n).sub_mem hf hf₀
    have diff (w : Point) : residual n f w = zonal n w - g w := by
      rw [← he₀]
      simp only [OMA.S_mo_264443.residual, g, Pi.sub_apply]
      ring
    have meridian (u v : ℝ) (hu : u^2 + v^2 = 1) (x t : ℝ)
        (ht : t^2 = 1 - x^2) : g (x,t*u,t*v) = 0 := by
      obtain ⟨A,B,ha,hb,h⟩ := parts u v g hg
      let r := fun i => Real.sqrt (1 - node n i ^ 2)
      have hr (i) : r i ^ 2 = 1 - node n i ^ 2 := by
        apply Real.sq_sqrt
        obtain ⟨hl,hh⟩ := node_mem_Icc (n := n) (i := i)
        nlinarith
      have sign (i : ℕ) (hi : i ≤ n) (s : ℝ) (hs : s^2 = 1 - node n i ^ 2) :
          0 ≤ (-1 : ℝ)^i * g (node n i,s*u,s*v) := by
        let w : Point := (node n i,s*u,s*v)
        have hw : w ∈ sphere := by
          change node n i ^ 2 + (s*u)^2 + (s*v)^2 = 1
          rw [mul_pow, mul_pow]
          nlinarith [congrArg (fun a : ℝ => s^2 * a) hu]
        have hbw := bound w ⟨hw,i,hi,rfl⟩
        have hmul : (-1 : ℝ)^i * residual n f w ≤ 1 := by
          apply le_of_abs_le
          rwa [abs_mul, abs_neg_one_pow, one_mul]
        have hz : zonal n w = (-1 : ℝ)^i := eval_T_real_node (Finset.mem_Iic.mpr hi)
        rw [diff, hz, mul_sub, ← mul_pow] at hmul
        norm_num at hmul
        change 0 ≤ (-1 : ℝ)^i * g w
        linarith
      have both (i : ℕ) (hi : i ≤ n) :
          0 ≤ (-1 : ℝ)^i * g (node n i,r i*u,r i*v) ∧
          0 ≤ (-1 : ℝ)^i * g (node n i,(-r i)*u,(-r i)*v) :=
        ⟨sign i hi _ (hr i), sign i hi _ (by rw [neg_sq, hr])⟩
      have hA : A = 0 := by
        apply alt A ha
        intro i hi
        rw [(h _ _ (hr i)).1, mul_add]
        exact add_nonneg (both i hi).1 (both i hi).2
      have hB : B = 0 := by
        apply unique B hb
        intro i hi
        obtain ⟨hs,hd⟩ := h _ _ (hr i)
        rw [hA, eval_zero] at hs
        obtain ⟨hp,hm⟩ := both i hi
        have eq : g (node n i,r i*u,r i*v) = g (node n i,(-r i)*u,(-r i)*v) := by
          apply mul_left_cancel₀ (show (-1 : ℝ)^i ≠ 0 by simp)
          linarith only [hp,hm,congrArg (fun a : ℝ => (-1 : ℝ)^i * a) hs]
        rw [hd, eq, sub_self, mul_zero]
      obtain ⟨hs,hd⟩ := h x t ht
      rw [hA, eval_zero] at hs
      rw [hB, eval_zero] at hd
      rcases eq_or_ne t 0 with rfl | ht'
      · simp only [neg_zero] at hs
        linarith
      · have := (mul_eq_zero.mp hd.symm).resolve_left ht'
        linarith
    rintro ⟨x,y,z⟩ hw
    change x^2 + y^2 + z^2 = 1 at hw
    rw [diff, sub_eq_self]
    let t := Real.sqrt (y^2 + z^2)
    have ht : t^2 = y^2 + z^2 := Real.sq_sqrt (by positivity)
    have htx : t^2 = 1 - x^2 := by linarith
    by_cases h0 : t = 0
    · have hy : y = 0 := by nlinarith [sq_nonneg z]
      have hz : z = 0 := by nlinarith [sq_nonneg y]
      simpa [h0, hy, hz] using meridian 1 0 (by norm_num) x t htx
    · have hu : (y/t)^2 + (z/t)^2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← ht, div_self (pow_ne_zero _ h0)]
      simpa [mul_div_cancel₀ _ h0] using meridian _ _ hu x t htx
  refine ⟨⟨f₀,hf₀,he₀⟩, hb, ?_, ?_⟩
  · intro f hf
    by_contra! h
    have eq := rigid f hf (fun w hw => (h w hw).le)
    have hw : ((1,0,0) : Point) ∈ sphere := by norm_num [sphere]
    have lt := h _ ⟨hw,0,Nat.zero_le _,node_eq_one.symm⟩
    rw [eq _ hw] at lt
    have hz : zonal n (1,0,0) = (-1 : ℝ)^0 := by
      simp [zonal]
    rw [hz, abs_neg_one_pow] at lt
    exact lt_irrefl _ lt
  · intro f hf
    refine ⟨rigid f hf, fun h w hw => ?_⟩
    rw [h w hw.1]
    exact hb w hw.1
