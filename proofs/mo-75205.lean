import OMAStatements.S_mo_75205

open Finset Filter Topology

namespace OMA.S_mo_75205


lemma im_track_nonneg (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) (hn : 1 ≤ n)
    (hrn : 0 < r n) (h : IsRolling n r s c A)
    (t : ℝ) : 0 ≤ (track n r c A t).im := by
  obtain ⟨_, h1, h2⟩ := h
  have key : ∀ i, 1 ≤ i → i ≤ n → ‖c i t - c 1 t‖ ≤ r 1 - r i := by
    intro i hi hin
    induction i with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have := ih hk (by omega)
        have h3 := (h2 k hk (by omega) t).2
        calc ‖c (k+1) t - c 1 t‖ = ‖(c (k+1) t - c k t) + (c k t - c 1 t)‖ := by
                congr 1; ring
          _ ≤ ‖c (k+1) t - c k t‖ + ‖c k t - c 1 t‖ := norm_add_le _ _
          _ ≤ r 1 - r (k+1) := by rw [h3]; linarith
  have hk := key n hn le_rfl
  have hc1 := (h1 t).1
  unfold track rimPoint
  have hnorm : ‖Complex.I * (r n : ℂ) * Complex.exp (((A n t + 0 : ℝ) : ℂ) * Complex.I)‖
      = r n := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hrn]; ring
  set z := Complex.I * (r n : ℂ) * Complex.exp (((A n t + 0 : ℝ) : ℂ) * Complex.I)
  have : ‖c n t - z - c 1 t‖ ≤ r 1 := by
    calc ‖c n t - z - c 1 t‖ = ‖(c n t - c 1 t) + (-z)‖ := by congr 1; ring
      _ ≤ ‖c n t - c 1 t‖ + ‖-z‖ := norm_add_le _ _
      _ ≤ r 1 := by rw [norm_neg, hnorm]; linarith
  have h4 := Complex.abs_im_le_norm (c n t - z - c 1 t)
  have h5 : (c 1 t).im = r 1 := by rw [hc1]; simp
  have h6 : (c n t - z - c 1 t).im = (c n t - z).im - r 1 := by rw [Complex.sub_im, h5]
  rw [h6] at h4
  have := neg_abs_le ((c n t - z).im - r 1)
  linarith

lemma build (n : ℕ) (hn : 1 ≤ n) (w ω : ℕ → ℝ) (hw : ∀ j, 1 ≤ j → j ≤ n → 0 < w j) :
    ∃ (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ),
      (∀ i, 1 ≤ i → i < n → r (i + 1) < r i) ∧ 0 < r n ∧ IsRolling n r s c A ∧
      ∀ t, track n r c A t = ((-(∑ j ∈ Ico 1 (n+1), w j * ω j) * t : ℝ) : ℂ) +
        Complex.I * ∑ j ∈ Ico 1 (n+1),
          ((w j : ℂ) - (w j : ℂ) * Complex.exp (((ω j * t : ℝ) : ℂ) * Complex.I)) := by
  set W : ℕ → ℝ := fun i => ∑ j ∈ Ico i (n+1), w j with hW
  set M : ℕ → ℝ := fun i => ∑ j ∈ Ico i (n+1), w j * ω j with hM
  have hWs : ∀ i, i ≤ n → W i = w i + W (i+1) := by
    intro i hi; simp only [hW]; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hMs : ∀ i, i ≤ n → M i = w i * ω i + M (i+1) := by
    intro i hi; simp only [hM]; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hWpos : ∀ i, 1 ≤ i → i ≤ n → 0 < W i := by
    intro i hi hin
    simp only [hW]
    apply Finset.sum_pos (fun j hj => hw j (by simp at hj; omega) (by simp at hj; omega))
      ⟨i, by simp; omega⟩
  have hWn : W n = w n := by simp [hW]
  have hMn : M n = w n * ω n := by simp [hM]
  let c : ℕ → ℝ → ℂ := fun i t => ((-M 1 * t : ℝ) : ℂ) + Complex.I * (W 1 : ℂ) -
      Complex.I * ∑ j ∈ Ico 1 i, (w j : ℂ) * Complex.exp (((ω j * t : ℝ) : ℂ) * Complex.I)
  let s : ℕ → ℝ := fun i => if i = 1 then -M 1 else W (i-1) * ω (i-1) - M (i-1)
  let A : ℕ → ℝ → ℝ := fun i t => M i / W i * t
  have hcs : ∀ i, 1 ≤ i → ∀ t, c (i+1) t = c i t -
      Complex.I * (w i : ℂ) * Complex.exp (((ω i * t : ℝ) : ℂ) * Complex.I) := by
    intro i hi t
    simp only [c]; rw [Finset.sum_Ico_succ_top hi]; ring
  refine ⟨W, s, c, A, ?_, ?_, ?_, ?_⟩
  · intro i hi hin; rw [hWs i (by omega)]; linarith [hw i hi (by omega)]
  · rw [hWn]; exact hw n hn le_rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi hin
      refine ⟨?_, by simp [A]⟩
      simp only [c]
      have : W 1 = ∑ j ∈ Ico 1 i, w j + W i := by
        simp only [hW]; rw [Finset.sum_Ico_consecutive _ hi (by omega)]
      rw [this]; push_cast; simp
      ring
    · intro t
      refine ⟨by simp [c, s]; ring, ?_⟩
      simp only [rimPoint, c, s, A, if_pos rfl]
      have hW1 : W 1 ≠ 0 := (hWpos 1 le_rfl hn).ne'
      have : M 1 / W 1 * t + -M 1 * t / W 1 = 0 := by field_simp; ring
      rw [this]; simp
    · intro i hi hin t
      have hWi := (hWpos i hi (by omega)).ne'
      have hWi1 := (hWpos (i+1) (by omega) (by omega)).ne'
      have hsi : s (i+1) = W i * ω i - M i := by
        simp only [s, show i+1 ≠ 1 by omega, if_false, Nat.add_sub_cancel]
      have e1 : A (i+1) t + s (i+1) * t / W (i+1) = ω i * t := by
        simp only [A]; rw [hsi, hWs i (by omega), hMs i (by omega)]; field_simp; ring
      have e2 : A i t + s (i+1) * t / W i = ω i * t := by
        simp only [A]; rw [hsi]; field_simp; ring
      unfold rimPoint
      rw [e1, e2, hcs i hi t]
      constructor
      · rw [hWs i (by omega)]; push_cast; ring
      · rw [show c i t - Complex.I * (w i : ℂ) * Complex.exp (((ω i * t : ℝ) : ℂ) * Complex.I)
            - c i t = -(Complex.I * (w i : ℂ) * Complex.exp (((ω i * t : ℝ) : ℂ) * Complex.I))
            by ring]
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw i hi (by omega)),
          hWs i (by omega)]
        ring
  · intro t
    have hwn := (hw n hn le_rfl).ne'
    have hA : A n t + 0 = ω n * t := by
      simp only [A]; rw [hMn, hWn]; field_simp; ring
    simp only [track, rimPoint]
    rw [hA, hWn]
    simp only [c, hW, hM]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_Ico_succ_top hn]
    push_cast
    ring

lemma formula_re_im (n : ℕ) (w ω : ℕ → ℝ) (t : ℝ) :
    let F : ℂ := ((-(∑ j ∈ Ico 1 (n+1), w j * ω j) * t : ℝ) : ℂ) +
        Complex.I * ∑ j ∈ Ico 1 (n+1),
          ((w j : ℂ) - (w j : ℂ) * Complex.exp (((ω j * t : ℝ) : ℂ) * Complex.I))
    F.re = ∑ j ∈ Ico 1 (n+1), w j * (Real.sin (ω j * t) - ω j * t) ∧
    F.im = ∑ j ∈ Ico 1 (n+1), w j * (1 - Real.cos (ω j * t)) := by
  intro F
  constructor
  · simp only [F, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.im_sum, Complex.re_sum, Complex.sub_im, Complex.sub_re, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re]
    have : ∀ x, w x * (Real.sin (ω x * t) - ω x * t) =
        w x * Real.sin (ω x * t) - w x * ω x * t := fun x => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub]
    ring_nf
    simp
  · simp only [F, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.im_sum, Complex.re_sum, Complex.sub_im, Complex.sub_re, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

lemma pair_sum (g : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Ico 1 (2*N+2), g j = g 1 + ∑ k ∈ range N, (g (2*k+2) + g (2*k+3)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)+2 = (2*N+2)+1+1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_succ]
    ring_nf

lemma family (N : ℕ) (b ν α δ : ℝ) (hb : 0 < b) (hα : 0 < α) :
    ∃ (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ),
      1 ≤ n ∧ (∀ i, 1 ≤ i → i < n → r (i + 1) < r i) ∧ 0 < r n ∧ IsRolling n r s c A ∧
      ∀ t, (track n r c A t).re = b * (ν * t - Real.sin (ν * t)) ∧
        (track n r c A t).im = b * (1 - Real.cos (ν * t)) +
          α * ∑ k ∈ range N, (1 - Real.cos (((k:ℝ)+1) * δ * t)) / ((k:ℝ)+1)^2 := by
  set w : ℕ → ℝ := fun j => if j = 1 then b else α / (2 * (((j/2 : ℕ) : ℝ))^2) with hw
  set ω : ℕ → ℝ := fun j => if j = 1 then -ν else
    if j % 2 = 0 then ((j/2 : ℕ) : ℝ) * δ else -(((j/2 : ℕ) : ℝ) * δ) with hω
  have hwpos : ∀ j, 1 ≤ j → j ≤ 2*N+1 → 0 < w j := by
    intro j hj _
    simp only [hw]
    split_ifs
    · exact hb
    · have : (1:ℝ) ≤ ((j/2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j/2)
      positivity
  obtain ⟨r, s, c, A, h1, h2, h3, h4⟩ := build (2*N+1) (by omega) w ω hwpos
  refine ⟨2*N+1, r, s, c, A, by omega, h1, h2, h3, fun t => ?_⟩
  obtain ⟨hre, him⟩ := formula_re_im (2*N+1) w ω t
  rw [h4 t, hre, him, pair_sum, pair_sum]
  have e1 : ∀ k : ℕ, (2*k+2)/2 = k+1 := fun k => by omega
  have e2 : ∀ k : ℕ, (2*k+3)/2 = k+1 := fun k => by omega
  have e3 : ∀ k : ℕ, (2*k+2) % 2 = 0 := fun k => by omega
  have e4 : ∀ k : ℕ, (2*k+3) % 2 = 1 := fun k => by omega
  have e5 : ∀ k : ℕ, 2*k+2 ≠ 1 := fun k => by omega
  have e6 : ∀ k : ℕ, 2*k+3 ≠ 1 := fun k => by omega
  simp only [hw, hω, e1, e2, e3, e4, e5, e6, if_true, if_false, one_ne_zero]
  push_cast
  simp only [Real.sin_neg, Real.cos_neg, neg_mul, Finset.mul_sum]
  constructor
  · rw [Finset.sum_eq_zero]
    · ring
    · intro k _; ring
  · congr 1
    apply Finset.sum_congr rfl; intro k _
    have : ((k:ℝ)+1) ≠ 0 := by positivity
    field_simp
    ring

lemma fourier_id (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    HasSum (fun n : ℕ => 1 / (n:ℝ)^2 * (1 - Real.cos (n * θ)))
      (Real.pi * θ / 2 - θ^2 / 4) := by
  have hpi := Real.pi_pos
  have hx : θ / (2 * Real.pi) ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; exact h1
  have hc := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hz := hasSum_zeta_two
  have hf : (fun n : ℕ => 1 / (n:ℝ)^2 * (1 - Real.cos (n * θ))) = fun n : ℕ =>
      1 / (n:ℝ) ^ 2 - 1 / (n:ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * n * (θ / (2 * Real.pi))) := by
    funext n
    have : 2 * Real.pi * n * (θ / (2 * Real.pi)) = n * θ := by field_simp
    rw [this]; ring
  have hv : Real.pi * θ / 2 - θ^2 / 4 = Real.pi ^ 2 / 6 -
      (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) *
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval
          (θ / (2 * Real.pi)) := by
    rw [show (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval
        (θ / (2 * Real.pi)) = bernoulliFun 2 (θ / (2 * Real.pi)) from rfl, bernoulliFun_two]
    simp only [Nat.factorial, Nat.cast_ofNat]
    field_simp
    norm_num
    ring
  rw [hf, hv]
  exact hz.sub hc

lemma tail_unif (η : ℝ) (hη : 0 < η) : ∃ K : ℕ, 1 ≤ K ∧ ∀ θ, 0 ≤ θ → θ ≤ 2 * Real.pi →
    |∑ n ∈ range K, 1 / (n:ℝ)^2 * (1 - Real.cos (n * θ)) - (Real.pi * θ / 2 - θ^2 / 4)| ≤ η := by
  set u : ℕ → ℝ := fun n => 2 * (1 / (n:ℝ)^2) with hu
  have hus : Summable u := (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 2
  have ht := tendsto_sum_nat_add u
  obtain ⟨K, hK⟩ := ((ht.eventually (gt_mem_nhds hη)).and (eventually_ge_atTop 1)).exists
  refine ⟨K, hK.2, fun θ h0 h1 => ?_⟩
  have hF := fourier_id θ h0 h1
  rw [← hF.tsum_eq, ← hF.summable.sum_add_tsum_nat_add K]
  rw [show ∀ a b : ℝ, a - (a + b) = -b from fun a b => by ring, abs_neg]
  have hg : HasSum (fun n => u (n + K)) (∑' n, u (n + K)) :=
    ((summable_nat_add_iff K).mpr hus).hasSum
  refine le_trans ?_ hK.1.le
  have := tsum_of_norm_bounded hg (f := fun n => 1 / ((n + K : ℕ) : ℝ)^2 *
      (1 - Real.cos ((n + K : ℕ) * θ))) (fun n => by
        simp only [hu, Real.norm_eq_abs]
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / ((n + K : ℕ) : ℝ)^2)]
        have h1 := Real.neg_one_le_cos (((n + K : ℕ) : ℝ) * θ)
        have h2 := Real.cos_le_one (((n + K : ℕ) : ℝ) * θ)
        rw [abs_of_nonneg (by linarith)]
        have : (0:ℝ) ≤ 1 / ((n + K : ℕ) : ℝ)^2 := by positivity
        nlinarith)
  simpa [Real.norm_eq_abs] using this

lemma suff (m X ε b ν α δ : ℝ) (N M : ℕ) (hb : 0 < b) (hα : 0 < α)
    (hν : ν = M * (2 * Real.pi)) (hbν : b * ν = X)
    (hbound : ∀ t ∈ Set.Icc (0:ℝ) 1, |b * (1 - Real.cos (ν * t)) +
          α * ∑ k ∈ range N, (1 - Real.cos (((k:ℝ)+1) * δ * t)) / ((k:ℝ)+1)^2 -
          m * (b * (ν * t - Real.sin (ν * t)))| < ε) :
    ∃ (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) (T : ℝ),
    1 ≤ n ∧ (∀ i, 1 ≤ i → i < n → r (i + 1) < r i) ∧ 0 < r n ∧
    IsRolling n r s c A ∧ 0 ≤ T ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ (track n r c A t).re ∧ (track n r c A t).re ≤ X ∧
      |(track n r c A t).im - (fun x => m * x) (track n r c A t).re| < ε) ∧
    (track n r c A T).re = X := by
  obtain ⟨n, r, s, c, A, hn, h1, h2, h3, h4⟩ := family N b ν α δ hb hα
  have hνpos : 0 ≤ ν := by rw [hν]; positivity
  refine ⟨n, r, s, c, A, 1, hn, h1, h2, h3, zero_le_one, fun t ht => ?_, ?_⟩
  · obtain ⟨hre, him⟩ := h4 t
    rw [hre, him]
    refine ⟨?_, ?_, hbound t ht⟩
    · have := Real.sin_le (mul_nonneg hνpos ht.1)
      have : 0 ≤ ν * t - Real.sin (ν * t) := by linarith
      positivity
    · rw [← hbν]
      have e : Real.sin (ν * t) = - Real.sin (ν - ν * t) := by
        have := Real.sin_nat_mul_two_pi_sub (ν - ν * t) M
        rw [← hν, show ν - (ν - ν * t) = ν * t by ring] at this
        exact this
      have := Real.sin_le (by nlinarith [ht.2] : 0 ≤ ν - ν * t)
      apply mul_le_mul_of_nonneg_left _ hb.le
      linarith
  · have h0 := Real.sin_nat_mul_two_pi_sub 0 M
    rw [sub_zero, Real.sin_zero, neg_zero, ← hν] at h0
    rw [(h4 1).1, mul_one, h0, sub_zero, hbν]

end OMA.S_mo_75205

theorem OMA.solution : type_of% @OMA.S_mo_75205.main := by
  open OMA.S_mo_75205 in
  intro m X hX
  constructor
  · intro h
    by_contra hm
    push_neg at hm
    obtain ⟨n, r, s, c, A, T, hn, _, hrn, hR, hT, hall, hend⟩ := h (-m * X) (mul_pos (neg_pos.mpr hm) hX)
    have h0 := im_track_nonneg n r s c A hn hrn hR T
    have h2 := (hall T ⟨hT, le_rfl⟩).2.2
    simp only [hend] at h2
    have := le_abs_self ((track n r c A T).im - m * X)
    linarith
  · intro hm ε hε
    have hpi := Real.pi_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * (2 + m) * X / (Real.pi * ε))
    have hMpos : (0:ℝ) < M := lt_of_le_of_lt (by positivity) hM
    set ν : ℝ := (M:ℝ) * (2 * Real.pi) with hνdef
    have hν : 0 < ν := by positivity
    set b : ℝ := X / ν with hbdef
    have hb : 0 < b := by positivity
    have hbν : b * ν = X := by rw [hbdef]; field_simp
    have key : 2 * (2 + m) * X < M * (Real.pi * ε) := (div_lt_iff₀ (by positivity)).mp hM
    have hbsmall : (2 + m) * b < ε / 4 := by
      rw [hbdef, ← mul_div_assoc, div_lt_iff₀ hν, hνdef]; linarith
    rcases hm.eq_or_lt with h0 | hpos
    · subst h0
      apply suff 0 X ε b ν 1 0 0 M hb one_pos rfl hbν
      intro t _
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, zero_mul, sub_zero]
      have h1 := Real.neg_one_le_cos (ν * t)
      have h2 := Real.cos_le_one (ν * t)
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · set δ := min Real.pi (Real.pi * ε / (4 * m * X)) with hδdef
      have hδ : 0 < δ := lt_min hpi (by positivity)
      have hδπ : δ ≤ Real.pi := min_le_left _ _
      have hδε : δ ≤ Real.pi * ε / (4 * m * X) := min_le_right _ _
      set α := 2 * m * X / (Real.pi * δ) with hαdef
      have hα : 0 < α := by positivity
      have hαδ : α * (Real.pi * δ) = 2 * m * X := by rw [hαdef]; field_simp
      obtain ⟨K, hK1, hK⟩ := tail_unif (ε / (4 * α)) (by positivity)
      apply suff m X ε b ν α δ (K - 1) M hb hα rfl hbν
      intro t ht
      obtain ⟨ht0, ht1⟩ := ht
      have hθ0 : 0 ≤ δ * t := by positivity
      have hθ1 : δ * t ≤ 2 * Real.pi := by
        have := mul_le_of_le_one_right hδ.le ht1; linarith
      have hS := hK (δ * t) hθ0 hθ1
      have hsum : ∑ k ∈ range (K - 1), (1 - Real.cos (((k:ℝ)+1) * δ * t)) / ((k:ℝ)+1)^2 =
          ∑ n ∈ range K, 1 / (n:ℝ)^2 * (1 - Real.cos (n * (δ * t))) := by
        obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul, Real.cos_zero, sub_self,
          mul_zero, add_zero]
        apply Finset.sum_congr rfl; intro k _
        push_cast; ring_nf
      rw [hsum]
      set S := ∑ n ∈ range K, 1 / (n:ℝ)^2 * (1 - Real.cos (n * (δ * t)))
      set L := Real.pi * (δ * t) / 2 - (δ * t)^2 / 4
      have E_eq : b * (1 - Real.cos (ν * t)) + α * S - m * (b * (ν * t - Real.sin (ν * t))) =
          b * (1 - Real.cos (ν * t)) + α * (S - L) - α * (δ * t)^2 / 4 +
            m * b * Real.sin (ν * t) := by
        simp only [L]; linear_combination (t/2) * hαδ - m * t * hbν
      rw [E_eq]
      have c1 := Real.neg_one_le_cos (ν * t)
      have c2 := Real.cos_le_one (ν * t)
      have s1 := Real.neg_one_le_sin (ν * t)
      have s2 := Real.sin_le_one (ν * t)
      have hSL : α * |S - L| ≤ ε / 4 := by
        have := mul_le_mul_of_nonneg_left hS hα.le
        rw [show α * (ε / (4 * α)) = ε / 4 by field_simp] at this
        exact this
      have hSL0 : |α * (S - L)| ≤ ε / 4 := by rw [abs_mul, abs_of_pos hα]; exact hSL
      have hSL' := abs_le.mp hSL0
      have hq : α * (δ * t)^2 / 4 ≤ ε / 8 := by
        have h1 : m * X * δ ≤ Real.pi * ε / 4 := by
          rw [le_div_iff₀ (by positivity)] at hδε; linarith
        have h2 : (δ * t)^2 ≤ δ^2 := by
          rw [mul_pow]
          have : t^2 ≤ 1 := by nlinarith
          exact mul_le_of_le_one_right (sq_nonneg δ) this
        have h3 : α * δ^2 = 2 * m * X * δ / Real.pi := by
          rw [eq_div_iff hpi.ne']; linear_combination δ * hαδ
        have h4 : α * (δ * t)^2 ≤ α * δ^2 := mul_le_mul_of_nonneg_left h2 hα.le
        have h5 : 2 * m * X * δ / Real.pi ≤ ε / 2 := by
          rw [div_le_iff₀ hpi]; linarith
        linarith
      have hq0 : 0 ≤ α * (δ * t)^2 / 4 := by positivity
      have hmb : 0 ≤ m * b := by positivity
      have ha1 : 0 ≤ b * (1 - Real.cos (ν * t)) := mul_nonneg hb.le (by linarith)
      have ha2 : b * (1 - Real.cos (ν * t)) ≤ 2 * b := by
        have := mul_le_mul_of_nonneg_left c1 hb.le; linarith
      have hd1 : m * b * Real.sin (ν * t) ≤ m * b := mul_le_of_le_one_right hmb s2
      have hd2 : -(m * b) ≤ m * b * Real.sin (ν * t) := by
        have := mul_le_mul_of_nonneg_left s1 hmb; linarith
      rw [abs_lt]
      constructor <;> linarith
