import OMAStatements.S_arxiv_2002_01904
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2002_01904 Finset

lemma cos_sum (r : ℕ) (hr : 0 < r) (d : ℤ) (hd : ¬ (r:ℤ) ∣ d) :
    ∑ m ∈ range r, Real.cos (2*Real.pi*d*m/r) = 0 := by
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = Complex.exp (2*Real.pi*Complex.I*d/r) := ⟨_, rfl⟩
  have h1 : x ≠ 1 := by
    intro h
    rw [hx, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    refine hd ⟨n, ?_⟩
    have hp : (2*Real.pi*Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have : (d:ℂ) = r * n := by
      rw [div_eq_iff hr'] at hn
      apply mul_left_cancel₀ hp
      linear_combination hn
    exact_mod_cast this
  have h2 : x ^ r = 1 := by
    rw [hx, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨d, by field_simp⟩
  have h3 : ∑ m ∈ range r, x^m = 0 := by
    have := geom_sum_mul x r
    rw [h2, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h1)
  have h4 := congrArg Complex.re h3
  rw [Complex.re_sum, Complex.zero_re] at h4
  rw [← h4]
  refine sum_congr rfl fun m _ => ?_
  rw [← Complex.exp_ofReal_mul_I_re, hx, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma sum_colorSet (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ colorSet (2*n+1), g k = ∑ k ∈ range n, g (2*k) := by
  have : colorSet (2*n+1) = (range n).image (fun k => 2*k) := by
    ext x
    simp only [colorSet, mem_filter, mem_range, mem_image, even_iff_two_dvd]
    constructor
    · rintro ⟨h, k, rfl⟩
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, h, rfl⟩
      exact ⟨by omega, k, rfl⟩
  rw [this, sum_image]
  intro a _ b _ h
  simpa using h

lemma sum_pair (n : ℕ) (h : ℕ → ℝ) :
    ∑ i ∈ range (2*n), h i = ∑ k ∈ range n, h (2*k) + ∑ k ∈ range n, h (2*k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

lemma half_sum (n : ℕ) (g : ℕ → ℝ) (h0 : g 0 = 0)
    (hs : ∀ m ≤ 2*n+1, g (2*n+1-m) = g m) :
    2 * ∑ k ∈ colorSet (2*n+1), g (k+1) = ∑ m ∈ range (2*n+1), g m := by
  rw [sum_colorSet n (fun k => g (k+1)), sum_range_succ', h0, sum_pair n (fun k => g (k+1)),
    ← sum_range_reflect (fun k => g (2*k+1+1)) n]
  have : ∑ j ∈ range n, g (2*(n-1-j)+1+1) = ∑ k ∈ range n, g (2*k+1) := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [← hs (2*k+1) (by omega)]
    congr 1
    omega
  rw [this]
  ring

lemma sin_ne (r n : ℕ) (ho : Odd r) (h1 : 1 ≤ n) (h2 : n ≤ r - 1) :
    Real.sin (2 * Real.pi * (n : ℝ) / (r : ℝ)) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hr : (r:ℝ) ≠ 0 := by
    have : r ≠ 0 := by omega
    exact_mod_cast this
  rw [eq_div_iff hr] at hk
  have : (r:ℝ) * k = 2 * n := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination hk
  have h3 : (r:ℤ) * k = ((2 * n : ℕ) : ℤ) := by
    push_cast
    exact_mod_cast this
  have h4 : r ∣ 2 * n := Int.natCast_dvd_natCast.mp ⟨k, h3.symm⟩
  have h5 : r ∣ n := (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.mpr ho)).mp h4
  have := Nat.le_of_dvd (by omega) h5
  omega

lemma sin_ne' (r : ℕ) (ho : Odd r) (h : 3 ≤ r) : Real.sin (2 * Real.pi / (r : ℝ)) ≠ 0 := by
  simpa using sin_ne r 1 ho le_rfl (by omega)

lemma sin_refl (r a m : ℕ) (hr : 0 < r) (hm : m ≤ r) :
    Real.sin (2*Real.pi*a*((r - m : ℕ):ℝ)/r) = - Real.sin (2*Real.pi*a*m/r) := by
  rw [← Real.sin_nat_mul_two_pi_sub _ a]
  congr 1
  have : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Nat.cast_sub hm]
  field_simp

lemma orth (r : ℕ) (ho : Odd r) (h3 : 3 ≤ r) (i j : ℕ) (hi : i ∈ colorSet r)
    (hj : j ∈ colorSet r) :
    ∑ k ∈ colorSet r, hopfMat r i k * hopfMat r k j = if i = j then totalDim r else 0 := by
  have hS := sin_ne' r ho h3
  simp only [colorSet, mem_filter, mem_range] at hi hj
  have hr : (r:ℝ) ≠ 0 := by
    have : r ≠ 0 := by omega
    exact_mod_cast this
  let g : ℕ → ℝ := fun m => Real.sin (2*Real.pi*((i+1:ℕ):ℝ)*m/r) *
    Real.sin (2*Real.pi*((j+1:ℕ):ℝ)*m/r)
  have key : 2 * ∑ k ∈ colorSet r, g (k+1) = ∑ m ∈ range r, g m := by
    obtain ⟨n, hn⟩ := id ho
    have hs : ∀ m ≤ r, g (r - m) = g m := by
      intro m hm
      simp only [g]
      rw [sin_refl r _ m (by omega) hm, sin_refl r _ m (by omega) hm]
      ring
    rw [hn] at hs ⊢
    exact half_sum n g (by simp [g]) hs
  have e1 : ∑ m ∈ range r, g m = (∑ m ∈ range r, Real.cos (2*Real.pi*((i:ℤ)-j : ℤ)*m/r)
      - ∑ m ∈ range r, Real.cos (2*Real.pi*((i:ℤ)+j+2 : ℤ)*m/r)) / 2 := by
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun m _ => ?_
    simp only [g]
    rw [show 2*Real.pi*(((i:ℤ)-j : ℤ):ℝ)*m/r = 2*Real.pi*((i+1:ℕ):ℝ)*m/r
        - 2*Real.pi*((j+1:ℕ):ℝ)*m/r by push_cast; ring,
      show 2*Real.pi*(((i:ℤ)+j+2 : ℤ):ℝ)*m/r = 2*Real.pi*((i+1:ℕ):ℝ)*m/r
        + 2*Real.pi*((j+1:ℕ):ℝ)*m/r by push_cast; ring, Real.cos_sub, Real.cos_add]
    ring
  have e2 : ∑ m ∈ range r, Real.cos (2*Real.pi*((i:ℤ)+j+2 : ℤ)*m/r) = 0 := by
    apply cos_sum r (by omega)
    rintro ⟨k, hk⟩
    obtain ⟨a, ha⟩ := hi.2
    obtain ⟨b, hb⟩ := hj.2
    obtain ⟨n, hn⟩ := ho
    have k1 : 0 < k := by
      by_contra hc
      have : (r:ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have k2 : k < 2 := by
      by_contra hc
      have : (r:ℤ) * 2 ≤ r * k := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have : k = 1 := by omega
    subst this
    omega
  have e3 : ∀ k ∈ colorSet r, hopfMat r i k * hopfMat r k j =
      g (k+1) / Real.sin (2 * Real.pi / (r : ℝ)) ^ 2 := by
    intro k _
    have hsgn : (-1:ℝ)^(i+k) * (-1)^(k+j) = 1 := by
      rw [← pow_add]
      apply Even.neg_one_pow
      have := hi.2.add hj.2
      rw [show i + k + (k + j) = (i + j) + 2*k by ring]
      exact this.add (even_two_mul k)
    simp only [hopfMat, qInt, g]
    rw [show 2 * Real.pi * (((i+1)*(k+1) : ℕ):ℝ)/r = 2*Real.pi*((i+1:ℕ):ℝ)*((k+1:ℕ):ℝ)/r by
      push_cast; ring,
      show 2 * Real.pi * (((k+1)*(j+1) : ℕ):ℝ)/r = 2*Real.pi*((j+1:ℕ):ℝ)*((k+1:ℕ):ℝ)/r by
      push_cast; ring, mul_mul_mul_comm, hsgn, one_mul, div_mul_div_comm, sq]
  rw [sum_congr rfl e3, ← sum_div]
  have e4 : ∑ k ∈ colorSet r, g (k+1) = if i = j then (r:ℝ)/4 else 0 := by
    split_ifs with hij
    · subst hij
      rw [e1, e2] at key
      simp at key
      linarith
    · rw [e1, e2, cos_sum r (by omega)] at key
      · linarith
      · intro hd
        have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
        omega
  rw [e4]
  split_ifs
  · rw [totalDim]
    field_simp
  · simp

lemma symm (r i j : ℕ) : hopfMat r i j = hopfMat r j i := by
  simp only [hopfMat, add_comm i j, mul_comm (i+1)]

lemma invol (r : ℕ) (ho : Odd r) (h3 : 3 ≤ r) (m : ℕ) (f : (Fin m → ℕ) → ℝ)
    (c : Fin m → ℕ) (hc : c ∈ colorings r m) :
    barrettFourier r m (barrettFourier r m f) c = totalDim r ^ m * f c := by
  have hc' := Fintype.mem_piFinset.mp hc
  simp only [barrettFourier, sum_mul]
  rw [sum_comm]
  have : ∀ d ∈ colorings r m, ∑ x ∈ colorings r m,
      f d * (∏ e, hopfMat r (d e) (x e)) * ∏ e, hopfMat r (x e) (c e)
      = if d = c then totalDim r ^ m * f c else 0 := by
    intro d hd
    have hd' := Fintype.mem_piFinset.mp hd
    simp only [mul_assoc, ← prod_mul_distrib]
    rw [← mul_sum, colorings, ← Finset.prod_univ_sum (fun _ : Fin m => colorSet r)
      (fun e k => hopfMat r (d e) k * hopfMat r k (c e)),
      prod_congr rfl fun e _ => orth r ho h3 (d e) (c e) (hd' e) (hc' e)]
    split_ifs with h
    · subst h
      simp [mul_comm]
    · obtain ⟨e, he⟩ := Function.ne_iff.mp h
      rw [prod_eq_zero (mem_univ e) (if_neg he), mul_zero]
  rw [sum_congr rfl this, sum_ite_eq' , if_pos hc]

lemma planch (r : ℕ) (ho : Odd r) (h3 : 3 ≤ r) (m : ℕ) (f : (Fin m → ℕ) → ℝ) :
    ∑ c ∈ colorings r m, barrettFourier r m f c ^ 2 =
          totalDim r ^ m * ∑ c ∈ colorings r m, f c ^ 2 := by
  calc _ = ∑ c ∈ colorings r m, ∑ d ∈ colorings r m,
        f d * (barrettFourier r m f c * ∏ e, hopfMat r (c e) (d e)) := by
        refine sum_congr rfl fun c _ => ?_
        rw [sq]
        nth_rw 2 [barrettFourier]
        rw [mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [prod_congr rfl fun e _ => symm r (d e) (c e)]
        ring
    _ = ∑ d ∈ colorings r m, f d * barrettFourier r m (barrettFourier r m f) d := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [← mul_sum]
        rfl
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun d hd => ?_
        rw [invol r ho h3 m f d hd]
        ring

lemma dim_pos (r : ℕ) (ho : Odd r) (h3 : 3 ≤ r) : 0 < totalDim r := by
  have := sin_ne' r ho h3
  have : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  unfold totalDim
  positivity

lemma bound (r : ℕ) (ho : Odd r) (h3 : 3 ≤ r) (m : ℕ) (f : (Fin m → ℕ) → ℝ) (g₀ : ℤ) (M : ℝ)
    (h : ∀ c' ∈ colorings r m, |totalDim r ^ (-g₀) * barrettFourier r m f c'| ≤ M)
    (c : Fin m → ℕ) (hc : c ∈ colorings r m) :
    f c ^ 2 ≤ totalDim r ^ (2 * g₀ - (m : ℤ)) * ((colorSet r).card : ℝ) ^ m * M ^ 2 := by
  have hN := dim_pos r ho h3
  have a1 : f c ^ 2 ≤ ∑ c ∈ colorings r m, f c ^ 2 :=
    single_le_sum (f := fun c => f c ^ 2) (fun _ _ => sq_nonneg _) hc
  have a2 : ∑ c ∈ colorings r m, barrettFourier r m f c ^ 2 ≤
      ∑ c ∈ colorings r m, totalDim r ^ (2*g₀) * M^2 := by
    refine sum_le_sum fun d hd => ?_
    have h1 := sq_le_sq' (abs_le.mp (h d hd)).1 (abs_le.mp (h d hd)).2
    have h2 : barrettFourier r m f d ^ 2 =
        totalDim r ^ (2*g₀) * (totalDim r ^ (-g₀) * barrettFourier r m f d)^2 := by
      rw [mul_pow, ← mul_assoc, ← zpow_natCast (totalDim r ^ (-g₀)) 2, ← zpow_mul,
        ← zpow_add₀ hN.ne']
      rw [show 2 * g₀ + -g₀ * ((2:ℕ):ℤ) = 0 by push_cast; ring, zpow_zero, one_mul]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (zpow_pos hN _).le
  rw [planch r ho h3, sum_const, nsmul_eq_mul] at a2
  have a3 : (colorings r m).card = (colorSet r).card ^ m := by
    simp [colorings, Fintype.card_piFinset]
  rw [a3] at a2
  push_cast at a2
  have hNm : 0 < totalDim r ^ m := pow_pos hN m
  rw [zpow_sub₀ hN.ne', zpow_natCast]
  refine a1.trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hNm]
  linarith

lemma qInt_ne (r n : ℕ) (ho : Odd r) (h3 : 3 ≤ r) (h1 : 1 ≤ n) (h2 : n ≤ r - 1) :
    qInt r n ≠ 0 := div_ne_zero (sin_ne r n ho h1 h2) (sin_ne' r ho h3)

lemma qFact_ne (r n : ℕ) (ho : Odd r) (h3 : 3 ≤ r) (h2 : n ≤ r - 1) : qFact r n ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i hi => ?_
  rw [mem_Icc] at hi
  exact qInt_ne r i ho h3 hi.1 (by omega)

lemma qIntC_eq (r n : ℕ) : qIntC r n = (qInt r n : ℂ) := by
  have key : ∀ k : ℕ, qRoot r ^ k - qRoot r ^ (-(k:ℤ)) =
      2 * Complex.I * Complex.sin (2 * Real.pi * k / r) := by
    intro k
    rw [zpow_neg, zpow_natCast, qRoot, ← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.sin]
    rw [show (k:ℂ) * (2 * Real.pi * Complex.I / r) = 2 * Real.pi * k / r * Complex.I by ring,
      show -(2 * Real.pi * k / r : ℂ) * Complex.I = -(2 * Real.pi * k / r * Complex.I) by ring]
    linear_combination (Complex.exp (2 * Real.pi * k / r * Complex.I)
      - Complex.exp (-(2 * Real.pi * k / r * Complex.I))) * Complex.I_sq
  have k1 := key 1
  simp only [pow_one, Nat.cast_one, zpow_neg, zpow_one, mul_one] at k1
  simp only [qIntC, qInt]
  rw [key n, k1, mul_div_mul_left _ _ (by simp)]
  push_cast
  rfl

end OMA_Helpers

open OMA.S_arxiv_2002_01904 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01904.main := by
  intro r ho h3
  have hr : (r:ℝ) ≠ 0 := by
    have : r ≠ 0 := by omega
    exact_mod_cast this
  have hprim : IsPrimitiveRoot (qRoot r) r := Complex.isPrimitiveRoot_exp r (by omega)
  have hH0 : ∀ i : ℕ, hopfMat r i 0 = qDelta r i := by
    intro i
    simp [hopfMat, qDelta]
  have h0 : 0 ∈ colorSet r := by
    simp only [colorSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simp⟩
  refine ⟨hprim.ne_one (by omega), hprim.pow_eq_one, sin_ne' r ho h3, dim_pos r ho h3,
    qIntC_eq r, ?_, ?_, ?_, fun n h1 h2 => qInt_ne r n ho h3 h1 h2, ?_, symm r, hH0,
    fun i hi j hj => orth r ho h3 i j hi hj,
    fun m f => ⟨invol r ho h3 m f, planch r ho h3 m f,
      fun g₀ M _ h c hc => bound r ho h3 m f g₀ M h c hc⟩, ?_, ?_⟩
  · simp [qInt, sin_ne' r ho h3]
  · simp [qInt, hr]
  · intro n hn
    have := sin_refl r 1 n (by omega) hn
    simp only [Nat.cast_one, mul_one] at this
    rw [qInt, qInt, this, neg_div]
  · have := orth r ho h3 0 0 h0 h0
    rw [if_pos rfl] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [symm r 0 k, hH0, sq]
  · rintro a b c ⟨ha, hb, hc, -, hs, h1, h2, h4⟩
    simp only [colorSet, Finset.mem_filter, Finset.mem_range] at ha hb hc
    have f1 := qFact_ne r ((a + b - c) / 2) ho h3 (by omega)
    have f2 := qFact_ne r ((a - b + c) / 2) ho h3 (by omega)
    have f3 := qFact_ne r ((b + c - a) / 2) ho h3 (by omega)
    have f4 := qFact_ne r ((a + b + c) / 2 + 1) ho h3 (by omega)
    exact ⟨f1, f2, f3, div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) f4)
      (mul_ne_zero (mul_ne_zero f1 f2) f3)⟩
  · rintro n₁ n₂ n₃ n₄ n₅ n₆ ⟨⟨a1, a2, a3, -, a5, a6, a7, a8⟩, ⟨-, b2, b3, -, b5, b6, b7, b8⟩,
      ⟨-, c2, -, -, c5, c6, c7, c8⟩, ⟨-, -, -, -, d5, d6, d7, d8⟩⟩
    simp only [colorSet, Finset.mem_filter, Finset.mem_range] at a1 a2 a3 b2 b3 c2
    obtain ⟨a1, m₁, rfl⟩ := a1
    obtain ⟨a2, m₂, rfl⟩ := a2
    obtain ⟨a3, m₃, rfl⟩ := a3
    obtain ⟨b2, m₅, rfl⟩ := b2
    obtain ⟨b3, m₆, rfl⟩ := b3
    obtain ⟨c2, m₄, rfl⟩ := c2
    intro T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ Tmax Qmin
    have t1 : T₁ = m₁ + m₂ + m₃ := by simp only [T₁]; omega
    have t2 : T₂ = m₁ + m₅ + m₆ := by simp only [T₂]; omega
    have t3 : T₃ = m₂ + m₄ + m₆ := by simp only [T₃]; omega
    have t4 : T₄ = m₃ + m₄ + m₅ := by simp only [T₄]; omega
    have q1 : Q₁ = m₁ + m₂ + m₄ + m₅ := by simp only [Q₁]; omega
    have q2 : Q₂ = m₁ + m₃ + m₄ + m₆ := by simp only [Q₂]; omega
    have q3 : Q₃ = m₂ + m₃ + m₅ + m₆ := by simp only [Q₃]; omega
    have hT : ∀ z, Tmax ≤ z ↔ (T₁ ≤ z ∧ T₂ ≤ z) ∧ (T₃ ≤ z ∧ T₄ ≤ z) := by
      intro z
      simp only [Tmax, max_le_iff]
    have hQ : ∀ z, z ≤ Qmin ↔ (z ≤ Q₁ ∧ z ≤ Q₂) ∧ z ≤ Q₃ := by
      intro z
      simp only [Qmin, le_min_iff]
    clear_value Tmax Qmin
    clear_value T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃
    subst t1 t2 t3 t4 q1 q2 q3
    constructor
    · rw [hT, hQ, hQ, hQ, hQ]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
    · intro z hz1 hz2
      obtain ⟨⟨u1, u2⟩, u3, u4⟩ := (hT z).mp hz1
      obtain ⟨⟨v1, v2⟩, v3⟩ := (hQ z).mp hz2
      clear hT hQ hz1 hz2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact qFact_ne r _ ho h3 (by omega)
