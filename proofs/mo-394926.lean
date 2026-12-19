import OMAStatements.S_mo_394926

open OMA.S_mo_394926
open Set Filter MeasureTheory
open scoped Topology Polynomial

noncomputable section

private lemma local_approximation (S : Set C(ℝ, ℂ)) (g : C(ℝ, ℂ)) :
    g ∈ closure S ↔
      ∀ (K : Set ℝ), IsCompact K → ∀ ε > 0,
        ∃ a ∈ S, ∀ x ∈ K, ‖a x - g x‖ < ε := by
  rw [mem_closure_iff_nhds]
  have hb := nhds_basis_uniformity
    ((Metric.uniformity_basis_dist (α := ℂ)).compactConvergenceUniformity) (x := g)
  constructor
  · intro h K hK ε hε
    have hs : {a : C(ℝ, ℂ) | ∀ x ∈ K, dist (a x) (g x) < ε} ∈ 𝓝 g :=
      hb.mem_iff.mpr ⟨⟨K, ε⟩, ⟨hK, hε⟩, Subset.rfl⟩
    obtain ⟨a, ha, haS⟩ := h _ hs
    exact ⟨a, haS, fun x hx => by rw [← dist_eq_norm]; exact ha x hx⟩
  · intro h U hU
    obtain ⟨⟨K, ε⟩, ⟨hK, hε⟩, hsub⟩ := hb.mem_iff.mp hU
    obtain ⟨a, ha, hdist⟩ := h K hK ε hε
    refine ⟨a, hsub (fun x hx => ?_), ha⟩
    change dist (a x) (g x) < ε
    rw [dist_eq_norm]
    exact hdist x hx

private def columns (F : ℕ → C(ℝ, ℂ)) {N : ℕ} (c : Fin N → ℂ) : C(ℝ, ℂ) :=
  ∑ n, c n • F n.val

private lemma columns_mem (F : ℕ → C(ℝ, ℂ)) {N : ℕ} (c : Fin N → ℂ) :
    columns F c ∈ Submodule.span ℂ (Set.range F) :=
  Submodule.sum_mem _ fun n _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self n.val))

private lemma columns_repr (F : ℕ → C(ℝ, ℂ)) {g : C(ℝ, ℂ)}
    (hg : g ∈ Submodule.span ℂ (Set.range F)) :
    ∃ (N : ℕ) (c : Fin N → ℂ), (∀ n, ‖c n‖ ≤ (N : ℝ)) ∧ columns F c = g := by
  classical
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  obtain ⟨M, hM⟩ := (w.support.image (fun n => ‖w n‖)).finite_toSet.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max (↑(w.support.sup id) : ℝ) M)
  have hs : w.support ⊆ Finset.range N := by
    intro n hn
    have hle : n ≤ w.support.sup id := Finset.le_sup (f := id) hn
    have hlt : (↑(w.support.sup id) : ℝ) < N := (le_max_left _ _).trans_lt hN
    exact Finset.mem_range.mpr (hle.trans_lt (by exact_mod_cast hlt))
  refine ⟨N, fun n => w n.val, ?_, ?_⟩
  · intro n
    by_cases hn : n.val ∈ w.support
    · have h := hM (Finset.mem_image.mpr ⟨n.val, hn, rfl⟩)
      exact h.trans ((le_max_right _ _).trans hN.le)
    · simp only [Finsupp.notMem_support_iff.mp hn, norm_zero, Nat.cast_nonneg]
  · change ∑ n : Fin N, (fun i : ℕ => w i • F i) n.val = g
    calc
      _ = ∑ i ∈ Finset.range N, w i • F i :=
        (Finset.sum_range (n := N) (fun i : ℕ => w i • F i)).symm
      _ = g := (Finsupp.sum_of_support_subset w hs (fun i (a : ℂ) => a • F i)
        (fun i _ => zero_smul ℂ (F i))).symm.trans hw

private lemma columns_apply (f : C(ℝ, ℂ)) (t : ℕ → ℝ) {N : ℕ} (c : Fin N → ℂ) (x : ℝ) :
    columns (fun n => shifted f (t n)) c x = ∑ n, c n * f (x + t n.val) := by
  simp [columns, ContinuousMap.coe_sum, shifted, smul_eq_mul]

private lemma feasible_window (f : C(ℝ, ℂ)) (s : ℝ) (t : ℕ → ℝ) (h : matrixTest f s t)
    (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℂ), ∀ y : ℝ, |y| < (r : ℝ) →
      ‖columns (fun n => shifted f (t n)) c (s * y) - gaussian (s * y)‖ ≤ ε := by
  classical
  obtain ⟨N, hN⟩ := h r ε hε
  let E (c : Fin N → ℂ) (y : ℝ) :=
    ‖(∑ n, c n * f (s * y + t n.val)) - gaussian (s * y)‖
  let B : Set (Fin N → ℂ) := Set.pi univ (fun _ => Metric.closedBall 0 (N : ℝ))
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let R (m : ℕ) : Set (Fin N → ℂ) :=
    {c | ∀ (d : ℕ) (j : ℤ), 0 < d → d ≤ m → |j| ≤ (r : ℤ) * d →
      E c ((j : ℝ) / (d : ℝ)) ≤ ε}
  have hR (m : ℕ) : IsClosed (R m) := by
    simp only [R, Set.ofPred_forall]
    repeat' (apply isClosed_iInter; intro)
    apply isClosed_le _ continuous_const
    unfold E
    fun_prop
  -- The coefficient budget lets one pass from all finite sections to a single vector.
  obtain ⟨c, _, hc⟩ := hB.inter_iInter_nonempty R hR (fun u => by
    obtain ⟨c, hc, hr⟩ := hN (u.sup id)
    refine ⟨c, ?_, ?_⟩
    · intro n _
      simpa [Metric.mem_closedBall, dist_zero_right] using hc n
    · simp only [mem_iInter]
      intro m hm d j hd hdm hj
      exact hr d j hd (hdm.trans (Finset.le_sup (f := id) hm)) hj)
  have hrat (q : ℚ) (hq : |(q : ℝ)| < (r : ℝ)) : E c q ≤ ε := by
    have hdc : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have hqc : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    have hj : |q.num| ≤ (r : ℤ) * q.den := by
      have hle := hq.le
      rw [hqc, abs_div, abs_of_pos hdc, div_le_iff₀ hdc] at hle
      exact_mod_cast hle
    rw [hqc]
    exact (mem_iInter.mp hc q.den) q.den q.num q.den_pos le_rfl hj
  refine ⟨N, c, fun y hy => ?_⟩
  rw [columns_apply]
  change E c y ≤ ε
  by_contra hn
  let U : Set ℝ := {z | |z| < (r : ℝ) ∧ ε < E c z}
  have ho₁ : IsOpen {z : ℝ | |z| < (r : ℝ)} := isOpen_lt continuous_abs continuous_const
  have ho₂ : IsOpen {z : ℝ | ε < E c z} :=
    isOpen_lt continuous_const (show Continuous (E c) from by dsimp [E]; fun_prop)
  have ho : IsOpen U := ho₁.inter ho₂
  have hyc := (Rat.denseRange_cast (𝕜 := ℝ)) y
  obtain ⟨_, hz, ⟨q, rfl⟩⟩ :=
    (mem_closure_iff_nhds.mp hyc) U (ho.mem_nhds ⟨hy, lt_of_not_ge hn⟩)
  exact (not_lt_of_ge (hrat q hz.1)) hz.2

private lemma matrix_iff (f : C(ℝ, ℂ)) (s : ℝ) (hs : s ≠ 0) (t : ℕ → ℝ) :
    matrixTest f s t ↔ gaussian ∈ closure
      (Submodule.span ℂ (Set.range fun n => shifted f (t n)) : Set C(ℝ, ℂ)) := by
  rw [local_approximation]
  constructor
  · intro h K hK ε hε
    have hKd := hK.image (f := fun x : ℝ => x / s) (by fun_prop)
    obtain ⟨R, hR⟩ := hKd.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨r, hr⟩ := exists_nat_gt R
    obtain ⟨N, c, hc⟩ := feasible_window f s t h r (ε / 2) (by positivity)
    refine ⟨_, columns_mem _ c, fun x hx => ?_⟩
    have hxd := hR (mem_image_of_mem (fun x : ℝ => x / s) hx)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxd
    have heq : s * (x / s) = x := by field_simp
    have he := hc (x / s) (hxd.trans_lt hr)
    rw [heq] at he
    exact he.trans_lt (half_lt_self hε)
  · intro h r ε hε
    let K := (fun y : ℝ => s * y) '' Icc (-(r : ℝ)) (r : ℝ)
    obtain ⟨a, ha, he⟩ := h K (isCompact_Icc.image (by fun_prop)) ε hε
    obtain ⟨N, c, hc, rfl⟩ := columns_repr _ ha
    refine ⟨N, fun m => ⟨c, hc, fun d j hd _ hj => ?_⟩⟩
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hq : |(j : ℝ) / (d : ℝ)| ≤ (r : ℝ) := by
      rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
      exact_mod_cast hj
    have hx : s * ((j : ℝ) / (d : ℝ)) ∈ K := mem_image_of_mem _ (abs_le.mp hq)
    simpa only [columns_apply] using (he _ hx).le

private def axis (b : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x => Real.exp (-(2 * b * x)), by fun_prop⟩

private def realEmbed (p : C(ℝ, ℝ)) : C(ℝ, ℂ) :=
  ⟨fun x => (p x : ℂ), Complex.continuous_ofReal.comp p.continuous⟩

private def translationSpan {ι : Type} (f : C(ℝ, ℂ)) (t : ι → ℝ) :
    Submodule ℂ C(ℝ, ℂ) :=
  Submodule.span ℂ (Set.range fun i => shifted f (t i))

private lemma weighted_polynomial (b : ℝ) (p : ℝ[X]) :
    gaussian * realEmbed (Polynomial.aeval (axis b) p) ∈
      translationSpan gaussian (fun n : ℕ => (n : ℝ) * b) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    have h : realEmbed (Polynomial.aeval (axis b) p + Polynomial.aeval (axis b) q) =
        realEmbed (Polynomial.aeval (axis b) p) + realEmbed (Polynomial.aeval (axis b) q) := by
      apply ContinuousMap.ext
      intro x
      exact Complex.ofReal_add _ _
    rw [h, mul_add]
    exact Submodule.add_mem _ hp hq
  | monomial n a =>
    have h : gaussian * realEmbed (Polynomial.aeval (axis b) (Polynomial.monomial n a)) =
        ((a * Real.exp (((n : ℝ) * b) ^ 2) : ℝ) : ℂ) • shifted gaussian ((n : ℝ) * b) := by
      rw [Polynomial.aeval_monomial]
      apply ContinuousMap.ext
      intro x
      have he : Real.exp (-(x ^ 2)) * (Real.exp (-(2 * b * x))) ^ n =
          Real.exp (((n : ℝ) * b) ^ 2) * Real.exp (-((x + (n : ℝ) * b) ^ 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      change (Real.exp (-(x ^ 2)) : ℂ) * ((a * Real.exp (-(2 * b * x)) ^ n : ℝ) : ℂ) =
        ((a * Real.exp (((n : ℝ) * b) ^ 2) : ℝ) : ℂ) *
          (Real.exp (-((x + (n : ℝ) * b) ^ 2)) : ℂ)
      exact_mod_cast (show Real.exp (-(x ^ 2)) * (a * Real.exp (-(2 * b * x)) ^ n) =
        (a * Real.exp (((n : ℝ) * b) ^ 2)) * Real.exp (-((x + (n : ℝ) * b) ^ 2)) by
          rw [mul_left_comm, he, mul_assoc])
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

-- A nonzero lattice of Gaussian translates is a weighted polynomial system.
private lemma gaussian_cyclic (b : ℝ) (hb : b ≠ 0) :
    Dense (translationSpan gaussian (fun n : ℕ => (n : ℝ) * b) : Set C(ℝ, ℂ)) := by
  intro g
  rw [local_approximation]
  intro K hK ε hε
  let A := (Polynomial.aeval (R := ℝ) (axis b)).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨axis b, ⟨axis b, ?_, rfl⟩, ?_⟩
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    change Real.exp (-(2 * b * x)) ≠ Real.exp (-(2 * b * y))
    intro h
    apply hxy
    have h' := Real.exp_injective h
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : -(2 : ℝ) ≠ 0) hb)
      (by linear_combination h')
  let u : C(ℝ, ℝ) := ⟨fun x => Real.exp (x ^ 2) * (g x).re, by fun_prop⟩
  let v : C(ℝ, ℝ) := ⟨fun x => Real.exp (x ^ 2) * (g x).im, by fun_prop⟩
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep u hK (show 0 < ε / 2 by positivity)
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep v hK (show 0 < ε / 2 by positivity)
  let P := Polynomial.aeval (axis b) p
  let Q := Polynomial.aeval (axis b) q
  let a := gaussian * realEmbed P + Complex.I • (gaussian * realEmbed Q)
  refine ⟨a, Submodule.add_mem _ (weighted_polynomial b p)
    (Submodule.smul_mem _ _ (weighted_polynomial b q)), fun x hx => ?_⟩
  have hw : ‖gaussian x‖ ≤ 1 := by
    change ‖(Real.exp (-(x ^ 2)) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
  have ht : gaussian x * ((u x : ℂ) + Complex.I * (v x : ℂ)) = g x := by
    have hInv : (Real.exp (-(x ^ 2)) : ℂ) * (Real.exp (x ^ 2) : ℂ) = 1 := by
      exact_mod_cast (show Real.exp (-(x ^ 2)) * Real.exp (x ^ 2) = 1 by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    change (Real.exp (-(x ^ 2)) : ℂ) *
      ((↑(Real.exp (x ^ 2) * (g x).re) : ℂ) +
        Complex.I * (↑(Real.exp (x ^ 2) * (g x).im) : ℂ)) = g x
    simp only [Complex.ofReal_mul]
    calc
      _ = ((Real.exp (-(x ^ 2)) : ℂ) * (Real.exp (x ^ 2) : ℂ)) *
          ((g x).re + (g x).im * Complex.I) := by ring
      _ = g x := by rw [hInv, one_mul, Complex.re_add_im]
  have he : a x - g x = gaussian x *
      ((↑(P x - u x) : ℂ) + Complex.I * (↑(Q x - v x) : ℂ)) := by
    rw [← ht]
    change (gaussian x * (P x : ℂ) + Complex.I * (gaussian x * (Q x : ℂ))) -
      gaussian x * ((u x : ℂ) + Complex.I * (v x : ℂ)) = _
    simp only [Complex.ofReal_sub]
    ring
  rw [he, norm_mul]
  calc
    _ ≤ 1 * (‖(↑(P x - u x) : ℂ)‖ + ‖Complex.I * (↑(Q x - v x) : ℂ)‖) :=
      mul_le_mul hw (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ < ε := by
      rw [one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      exact (add_lt_add (hp x hx) (hq x hx)).trans_le (by linarith)

private def shiftCLM (t : ℝ) : C(ℝ, ℂ) →L[ℂ] C(ℝ, ℂ) where
  toFun g := shifted g t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_precomp _

private lemma shift_span {ι : Type} (f : C(ℝ, ℂ)) (t : ι → ℝ) (a : ℝ)
    (ht : ∀ i, ∃ j, t j = a + t i) :
    Set.MapsTo (shiftCLM a) (translationSpan f t : Set C(ℝ, ℂ)) (translationSpan f t) := by
  change translationSpan f t ≤ (translationSpan f t).comap (shiftCLM a).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := ht i
  have he : shiftCLM a (shifted f (t i)) = shifted f (t j) := by
    apply ContinuousMap.ext
    intro x
    change f (x + a + t i) = f (x + t j)
    rw [hj, add_assoc]
  exact show shiftCLM a (shifted f (t i)) ∈ translationSpan f t from
    he ▸ Submodule.subset_span ⟨j, rfl⟩

private lemma probe_iff (S : Submodule ℂ C(ℝ, ℂ)) (b : ℝ) (hb : b ≠ 0)
    (hstable : ∀ n : ℕ, MapsTo (shiftCLM ((n : ℝ) * b)) (S : Set C(ℝ, ℂ)) S) :
    Dense (S : Set C(ℝ, ℂ)) ↔ gaussian ∈ closure (S : Set C(ℝ, ℂ)) := by
  refine ⟨fun h => h gaussian, fun h g => ?_⟩
  have hle : translationSpan gaussian (fun n : ℕ => (n : ℝ) * b) ≤ S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change (shiftCLM ((n : ℝ) * b)) gaussian ∈ closure (S : Set C(ℝ, ℂ))
    exact closure_mono (hstable n |>.image_subset)
      (mem_closure_image (shiftCLM _).continuous.continuousAt h)
  exact closure_minimal hle isClosed_closure (gaussian_cyclic b hb g)

private lemma rational_shift_dense : DenseRange rationalShift := by
  apply (Rat.denseRange_cast (𝕜 := ℝ)).mono
  rintro _ ⟨q, rfl⟩
  exact ⟨Encodable.encode q, by simp [rationalShift, Encodable.encodek]⟩

private lemma rational_closure (f : C(ℝ, ℂ)) :
    closure (translationSpan f rationalShift : Set C(ℝ, ℂ)) =
      closure (translationSpan f (id : ℝ → ℝ) : Set C(ℝ, ℂ)) := by
  apply le_antisymm
  · apply closure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨rationalShift n, rfl⟩
  · apply closure_minimal _ isClosed_closure
    change translationSpan f (id : ℝ → ℝ) ≤ (translationSpan f rationalShift).topologicalClosure
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    have hc : Continuous (shifted f) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : ℝ × ℝ => f (z.2 + z.1))
      fun_prop
    change shifted f t ∈ closure (translationSpan f rationalShift : Set C(ℝ, ℂ))
    apply closure_mono _ (mem_closure_image hc.continuousAt (rational_shift_dense t))
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨n, rfl⟩

private lemma fixed_shift_invariant (f : C(ℝ, ℂ)) (b : ℝ) (n : ℕ) :
    MapsTo (shiftCLM ((n : ℝ) * b))
      (translationSpan f (fun i : ℕ => (i : ℝ) * b) : Set C(ℝ, ℂ))
      (translationSpan f (fun i : ℕ => (i : ℝ) * b)) := by
  apply shift_span
  intro i
  exact ⟨n + i, by push_cast; ring⟩

private lemma difference_cyclic (b : ℝ) (hb : b ≠ 0) :
    Dense (translationSpan (gaussian - shifted gaussian b) (fun n : ℕ => (n : ℝ) * b) :
      Set C(ℝ, ℂ)) := by
  let f := gaussian - shifted gaussian b
  let S := translationSpan f (fun n : ℕ => (n : ℝ) * b)
  change Dense (S : Set C(ℝ, ℂ))
  rw [probe_iff S b hb (fixed_shift_invariant f b), local_approximation]
  -- The partial sums of the translates of the difference telescope.
  have htel (N : ℕ) : gaussian - shifted gaussian ((N : ℝ) * b) ∈ S := by
    induction N with
    | zero =>
      have he : gaussian - shifted gaussian (((0 : ℕ) : ℝ) * b) = 0 := by
        apply ContinuousMap.ext
        intro x
        simp [shifted]
      rw [he]
      exact S.zero_mem
    | succ N ih =>
      have he : gaussian - shifted gaussian (((N + 1 : ℕ) : ℝ) * b) =
          (gaussian - shifted gaussian ((N : ℝ) * b)) + shifted f ((N : ℝ) * b) := by
        apply ContinuousMap.ext
        intro x
        change gaussian x - gaussian (x + ((N + 1 : ℕ) : ℝ) * b) =
          (gaussian x - gaussian (x + (N : ℝ) * b)) +
            (gaussian (x + (N : ℝ) * b) - gaussian (x + (N : ℝ) * b + b))
        have heq : x + ((N + 1 : ℕ) : ℝ) * b = x + (N : ℝ) * b + b := by
          push_cast
          ring
        rw [heq]
        abel
      rw [he]
      exact S.add_mem ih (Submodule.subset_span ⟨N, rfl⟩)
  intro K hK ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + (L : ℝ) + 1) / |b|)
  have hNb := (div_lt_iff₀ (abs_pos.mpr hb)).mp hN
  refine ⟨_, htel N, fun x hx => ?_⟩
  have hxR := hR hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxR
  let z : ℝ := x + (N : ℝ) * b
  have htriangle := abs_add_le z (-x)
  have hz : z + -x = (N : ℝ) * b := by dsimp [z]; ring
  rw [hz, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at htriangle
  have hbig : (L : ℝ) + 1 < |z| := by linarith
  have hsq : 1 / ε < z ^ 2 + 1 := by
    rw [← sq_abs]
    have hh : (1 : ℝ) ≤ |z| := by linarith [Nat.cast_nonneg (α := ℝ) L]
    nlinarith [mul_nonneg (abs_nonneg z) (sub_nonneg.mpr hh)]
  have hexp : 1 / ε < Real.exp (z ^ 2) :=
    hsq.trans_le (by simpa [add_comm] using Real.add_one_le_exp (z ^ 2))
  change ‖gaussian x - gaussian z - gaussian x‖ < ε
  rw [show gaussian x - gaussian z - gaussian x = -gaussian z by abel, norm_neg]
  change ‖(Real.exp (-(z ^ 2)) : ℂ)‖ < ε
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← one_div]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hexp)

theorem OMA.solution : type_of% @OMA.S_mo_394926.main := by
  constructor
  · intro f
    constructor
    · intro b hb
      rw [matrix_iff f b hb]
      exact probe_iff _ b hb (fixed_shift_invariant f b)
    · rw [matrix_iff f 1 one_ne_zero]
      change Dense (translationSpan f (id : ℝ → ℝ) : Set C(ℝ, ℂ)) ↔
        gaussian ∈ closure (translationSpan f rationalShift : Set C(ℝ, ℂ))
      rw [rational_closure]
      apply probe_iff _ 1 one_ne_zero
      intro n
      apply shift_span
      exact fun t => ⟨(n : ℝ) * 1 + t, rfl⟩
  · intro b hb
    let f := gaussian - shifted gaussian b
    have hg : Integrable (gaussian : ℝ → ℂ) := by
      have h : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) := by
        simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
      exact Complex.ofRealCLM.integrable_comp h
    have ht : Integrable (fun x : ℝ => gaussian (x + b)) := hg.comp_add_right b
    have hd := difference_cyclic b hb
    refine ⟨f, hg.sub ht, ?_, hd, hd.mono ?_⟩
    · have hz : (∫ x : ℝ, f x) = 0 := by
        change (∫ x : ℝ, gaussian x - gaussian (x + b)) = 0
        rw [integral_sub hg ht, integral_add_right_eq_self, sub_self]
      simpa [Real.fourier_real_eq_integral_exp_smul] using hz
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact Submodule.subset_span ⟨(n : ℝ) * b, rfl⟩
