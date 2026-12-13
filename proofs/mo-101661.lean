import OMAStatements.S_mo_101661
import Mathlib

namespace OMA.W232

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma inner_grad (φ : E → ℝ) (x v : E) : inner ℝ (gradient φ x) v = fderiv ℝ φ x v := by
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

omit [CompleteSpace E] in
lemma conv_fd {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hd : Differentiable ℝ φ) (x y : E) :
    φ x + fderiv ℝ φ x (y - x) ≤ φ y := by
  have hc : ConvexOn ℝ Set.univ (φ ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)) := by
    simpa using hφ.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
  have hder : HasDerivAt (φ ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)) (fderiv ℝ φ x (y - x)) (0:ℝ) := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ x) ((AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E) (0:ℝ)) := by
      simpa using (hd x).hasFDerivAt
    exact h1.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hder
  simp [slope] at this
  have e := map_sub (fderiv ℝ φ x) y x
  linarith

omit [CompleteSpace E] in
lemma sconv_fd {f : E → ℝ} {μ : ℝ} (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    (x y : E) : f x + fderiv ℝ f x (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  rw [strongConvexOn_iff_convex] at hf
  have hn : ∀ z : E, HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • (innerSL ℝ z)) z :=
    fun z => (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hd' : Differentiable ℝ (fun x => f x - μ / 2 * ‖x‖ ^ 2) :=
    fun z => ((hd z).hasFDerivAt.sub ((hn z).const_mul (μ / 2))).differentiableAt
  have h := conv_fd hf hd' x y
  have e : fderiv ℝ (fun x => f x - μ / 2 * ‖x‖ ^ 2) x (y - x) =
      fderiv ℝ f x (y - x) - μ * inner ℝ x (y - x) := by
    have hh := ((hd x).hasFDerivAt.sub ((hn x).const_mul (μ / 2))).fderiv
    change fderiv ℝ (fun x => f x - μ / 2 * ‖x‖ ^ 2) x = _ at hh
    rw [hh]
    simp
    ring
  rw [e] at h
  have e2 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * inner ℝ x (y - x) := by
    rw [@norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  rw [e2]
  linarith

lemma pen [ProperSpace E] {f g : E → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hdf : Differentiable ℝ f) (hdg : Differentiable ℝ g) (xs : E) (hxs : ∀ y, g xs ≤ g y)
    (hmin : ∀ y, (∀ w, g y ≤ g w) → f xs ≤ f y) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → ∀ y, f xs - ε ≤ f y + t * (g y - g xs) := by
  set S : Set E := {y | f y ≤ f xs - ε} with hS
  have hcl : IsClosed S := isClosed_le hdf.continuous continuous_const
  have hbd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := xs) (r := 2 * ‖fderiv ℝ f xs‖ / μ)).subset (fun y hy => ?_)
    have h1 := sconv_fd hf hdf xs y
    have h2 : f y ≤ f xs - ε := hy
    have h3 : |fderiv ℝ f xs (y - xs)| ≤ ‖fderiv ℝ f xs‖ * ‖y - xs‖ := by
      rw [← Real.norm_eq_abs]; exact (fderiv ℝ f xs).le_opNorm _
    have h4 := (abs_le.1 h3).1
    rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hμ]
    by_contra hcon
    have hcon := not_le.mp hcon
    have hr : 0 ≤ ‖y - xs‖ := norm_nonneg _
    have hD : 0 ≤ ‖fderiv ℝ f xs‖ := norm_nonneg _
    nlinarith
  have hcp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hcl hbd
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun t ht y => ?_⟩
    have hy : y ∉ S := by rw [he]; exact Set.notMem_empty y
    have hy' : f xs - ε < f y := not_le.mp hy
    have := mul_nonneg (by linarith : (0:ℝ) ≤ t) (sub_nonneg.2 (hxs y))
    linarith
  · obtain ⟨y0, hy0, hm0⟩ := hcp.exists_isMinOn hne hdg.continuous.continuousOn
    obtain ⟨y1, hy1, hm1⟩ := hcp.exists_isMinOn hne hdf.continuous.continuousOn
    have hc : 0 < g y0 - g xs := by
      rcases (sub_nonneg.2 (hxs y0)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 : f xs ≤ f y0 := hmin y0 (fun w => by linarith [hxs w])
        have h2 : f y0 ≤ f xs - ε := hy0
        linarith
    refine ⟨max 1 ((f xs - ε - f y1) / (g y0 - g xs)), lt_max_of_lt_left one_pos, fun t ht y => ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : (f xs - ε - f y1) / (g y0 - g xs) ≤ t := le_trans (le_max_right _ _) ht
    rw [div_le_iff₀ hc] at ht2
    by_cases hy : y ∈ S
    · have h1 : f y1 ≤ f y := hm1 hy
      have h2 : g y0 ≤ g y := hm0 hy
      have h3 : t * (g y0 - g xs) ≤ t * (g y - g xs) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · have hy' : f xs - ε < f y := not_le.mp hy
      have := mul_nonneg (by linarith : (0:ℝ) ≤ t) (sub_nonneg.2 (hxs y))
      linarith

lemma ode_decay (h d : ℝ → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hder : ∀ t, 0 < t → HasDerivAt h (d t) t)
    (key : ∀ ε' : ℝ, 0 < ε' → ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → t * d t ≤ -μ * h t + 2 * ε') :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ t, N ≤ t → h t < ε := by
  intro ε hε
  obtain ⟨T, hT, hkey⟩ := key (μ * ε / 4) (by positivity)
  have hwder : ∀ t, 0 < t → HasDerivAt (fun t => t ^ μ * (h t - ε / 2))
      (μ * t ^ (μ - 1) * (h t - ε / 2) + t ^ μ * d t) t :=
    fun t ht => (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).mul ((hder t ht).sub_const _)
  have hanti : AntitoneOn (fun t => t ^ μ * (h t - ε / 2)) (Set.Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · intro t ht
      exact (hwder t (lt_of_lt_of_le hT ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hwder t (lt_trans hT ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := lt_trans hT ht
      rw [(hwder t htpos).deriv]
      have hk := hkey t (le_of_lt ht)
      have e : t ^ μ = t ^ (μ - 1) * t := by
        rw [Real.rpow_sub_one htpos.ne']
        field_simp
      rw [e]
      have hp : 0 < t ^ (μ - 1) := Real.rpow_pos_of_pos htpos _
      have h0 : μ * (h t - ε / 2) + t * d t ≤ 0 := by linarith
      have h1 : t ^ (μ - 1) * (μ * (h t - ε / 2) + t * d t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp.le h0
      linarith
  have htend := (tendsto_rpow_neg_atTop hμ).const_mul (T ^ μ * (h T - ε / 2))
  rw [mul_zero] at htend
  have hev := (tendsto_order.1 htend).2 (ε / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N0 T, fun t ht => ?_⟩
  have ht1 : N0 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : T ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := lt_of_lt_of_le hT ht2
  have h1 := hN0 t ht1
  have h2 : t ^ μ * (h t - ε / 2) ≤ T ^ μ * (h T - ε / 2) :=
    hanti (Set.mem_Ici.2 (le_refl T)) (Set.mem_Ici.2 ht2) ht2
  have hp : 0 < t ^ (-μ) := Real.rpow_pos_of_pos htpos _
  have e : t ^ (-μ) * t ^ μ = 1 := by
    rw [← Real.rpow_add htpos, neg_add_cancel, Real.rpow_zero]
  have h3 : t ^ (-μ) * (t ^ μ * (h t - ε / 2)) ≤ t ^ (-μ) * (T ^ μ * (h T - ε / 2)) :=
    mul_le_mul_of_nonneg_left h2 hp.le
  rw [← mul_assoc, e, one_mul] at h3
  linarith

lemma main_aux [ProperSpace E] (f g : E → ℝ) (μ : ℝ) (x : ℝ → E) (xs : E)
    (hμ : 0 < μ) (hdf : Differentiable ℝ f) (hdg : Differentiable ℝ g)
    (hf : StrongConvexOn Set.univ μ f) (hg : ConvexOn ℝ Set.univ g)
    (hxs : ∀ y, g xs ≤ g y) (hmin : ∀ y, (∀ w, g y ≤ g w) → f xs ≤ f y)
    (hx : ∀ t : ℝ, 0 < t → HasDerivAt x (-((1 / t) • gradient f (x t)) - gradient g (x t)) t) :
    Filter.Tendsto x Filter.atTop (nhds xs) := by
  have hder : ∀ t, 0 < t → HasDerivAt (fun t => ‖x t - xs‖ ^ 2)
      ((fun t => 2 * inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t))) t) t :=
    fun t ht => ((hx t ht).sub_const xs).norm_sq
  have key : ∀ ε' : ℝ, 0 < ε' → ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t →
      t * ((fun t => 2 * inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t))) t) ≤
        -μ * (fun t => ‖x t - xs‖ ^ 2) t + 2 * ε' := by
    intro ε' hε'
    obtain ⟨T, hT, hTt⟩ := pen hμ hf hdf hdg xs hxs hmin ε' hε'
    refine ⟨T, hT, fun t ht => ?_⟩
    have htpos : 0 < t := lt_of_lt_of_le hT ht
    have h1 := hTt t ht (x t)
    have h2 := conv_fd hg hdg (x t) xs
    have h3 := sconv_fd hf hdf (x t) xs
    have e1 : fderiv ℝ g (x t) (xs - x t) = -fderiv ℝ g (x t) (x t - xs) := by
      rw [← map_neg, neg_sub]
    have e2 : fderiv ℝ f (x t) (xs - x t) = -fderiv ℝ f (x t) (x t - xs) := by
      rw [← map_neg, neg_sub]
    have e3 : ‖xs - x t‖ = ‖x t - xs‖ := norm_sub_rev _ _
    rw [e1] at h2
    rw [e2, e3] at h3
    have e4 : inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t)) =
        -(1 / t) * fderiv ℝ f (x t) (x t - xs) - fderiv ℝ g (x t) (x t - xs) := by
      rw [inner_sub_right, inner_neg_right, inner_smul_right, real_inner_comm, inner_grad,
        real_inner_comm, inner_grad]
      ring
    dsimp only
    rw [e4]
    generalize fderiv ℝ f (x t) (x t - xs) = A at *
    generalize fderiv ℝ g (x t) (x t - xs) = B at *
    have e5 : t * (2 * (-(1 / t) * A - B)) = -2 * A - 2 * (t * B) := by
      field_simp
    rw [e5]
    have h5 : t * (g (x t) - g xs) ≤ t * B := mul_le_mul_of_nonneg_left (by linarith) htpos.le
    linarith
  have dec := ode_decay _ _ μ hμ hder key
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := dec (ε ^ 2) (by positivity)
  refine ⟨N, fun t ht => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hN t ht)

end OMA.W232

theorem OMA.solution : type_of% @OMA.S_mo_101661.main := by
  intro n f g μ x xs hμ hdf hdg hf hg hxs hmin hx
  exact OMA.W232.main_aux f g μ x xs hμ hdf hdg hf hg hxs hmin hx
