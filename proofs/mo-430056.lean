import OMAStatements.S_mo_430056

namespace OMA.S_mo_430056

theorem easy_dir (U C : Set S2) (x y : S2) (hx : x ∉ U) (hy : y ∉ U)
    (h : connectedComponentIn Uᶜ x = connectedComponentIn Uᶜ y) (hC : C ⊆ U)
    (hs : Separates C x y) : False := by
  obtain ⟨hxC, hyC, hne⟩ := hs
  have hsub : connectedComponentIn Uᶜ x ⊆ Cᶜ := fun z hz =>
    fun hzC => (connectedComponentIn_subset _ _ hz) (hC hzC)
  have hyK : y ∈ connectedComponentIn Uᶜ x := h ▸ mem_connectedComponentIn hy
  have := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) hsub hyK
  exact hne (connectedComponentIn_eq this)

theorem sep_of_cover (C V W : Set S2) (x y : S2) (hV : IsOpen V) (hW : IsOpen W)
    (hVW : Disjoint V W) (hcov : Cᶜ ⊆ V ∪ W) (hxV : x ∈ V) (hyW : y ∈ W)
    (hxC : x ∉ C) (hyC : y ∉ C) : Separates C x y := by
  refine ⟨hxC, hyC, fun h => ?_⟩
  have hy : y ∈ connectedComponentIn Cᶜ x := h ▸ mem_connectedComponentIn hyC
  have hsub := (isPreconnected_connectedComponentIn (x := x) (F := Cᶜ)).subset_or_subset hV hW
    hVW ((connectedComponentIn_subset _ _).trans hcov)
  rcases hsub with h1 | h1
  · exact Set.disjoint_left.mp hVW (h1 hy) hyW
  · exact Set.disjoint_left.mp hVW hxV (h1 (mem_connectedComponentIn hxC))

theorem clopen_split (K : Set S2) (hK : IsClosed K) (x y : S2) (hx : x ∈ K) (hy : y ∈ K)
    (hne : connectedComponentIn K x ≠ connectedComponentIn K y) :
    ∃ A : Set S2, IsClosed A ∧ IsClosed (K \ A) ∧ A ⊆ K ∧ x ∈ A ∧ y ∉ A := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hy' : (⟨y, hy⟩ : K) ∉ connectedComponent (⟨x, hx⟩ : K) := by
    intro h
    apply hne
    apply connectedComponentIn_eq
    rw [connectedComponentIn_eq_image hx]
    exact ⟨_, h, rfl⟩
  rw [connectedComponent_eq_iInter_isClopen] at hy'
  simp only [Set.mem_iInter, not_forall] at hy'
  obtain ⟨⟨s, hs, hxs⟩, hys⟩ := hy'
  refine ⟨(↑) '' s, hK.isClosedEmbedding_subtypeVal.isClosedMap _ hs.1, ?_, ?_, ⟨_, hxs, rfl⟩, ?_⟩
  · have : K \ ((↑) '' s) = (↑) '' sᶜ := by
      ext z; constructor
      · rintro ⟨hzK, hz⟩; exact ⟨⟨z, hzK⟩, fun h => hz ⟨_, h, rfl⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, fun ⟨v, hv, hvw⟩ => hw (Subtype.ext hvw ▸ hv)⟩
    rw [this]; exact hK.isClosedEmbedding_subtypeVal.isClosedMap _ hs.compl.1
  · rintro _ ⟨w, -, rfl⟩; exact w.2
  · rintro ⟨w, hw, hwy⟩
    have : w = ⟨y, hy⟩ := Subtype.ext hwy
    exact hys (this ▸ hw)

abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

section W
open Complex
open Complex

noncomputable def θ (z u w : ℂ) : ℝ := arg ((w - z) / (u - z))

noncomputable def wind {k : ℕ} (z : ℂ) (P : Fin k → ℂ) : ℝ :=
  ∑ i, θ z (P i) (P (finRotate k i))

theorem exp_arg_mul_I' {x : ℂ} (hx : x ≠ 0) : exp (arg x * I) = x / (‖x‖ : ℂ) := by
  have h := norm_mul_exp_arg_mul_I x
  have : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  field_simp
  rw [mul_comm]; exact h

theorem wind_int {k : ℕ} (z : ℂ) (P : Fin k → ℂ) (hP : ∀ i, P i ≠ z) :
    ∃ n : ℤ, wind z P = n * (2 * Real.pi) := by
  have hne : ∀ i, P i - z ≠ 0 := fun i => sub_ne_zero.mpr (hP i)
  have hq : ∀ i, (P (finRotate k i) - z) / (P i - z) ≠ 0 := fun i => div_ne_zero (hne _) (hne _)
  have hprod : ∏ i, (P (finRotate k i) - z) / (P i - z) = 1 := by
    rw [Finset.prod_div_distrib, Equiv.prod_comp (finRotate k) (fun i => P i - z)]
    exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => hne i)
  have hexp : exp ((wind z P : ℂ) * I) = 1 := by
    unfold wind θ
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    simp_rw [exp_arg_mul_I' (hq _)]
    rw [Finset.prod_div_distrib, hprod]
    simp only [← Complex.ofReal_prod, ← norm_prod, hprod, norm_one, Complex.ofReal_one, div_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

theorem arg_div_eq_sub {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : -Real.pi < arg x - arg y) (h2 : arg x - arg y ≤ Real.pi) :
    arg (x / y) = arg x - arg y := by
  have := Complex.arg_div_coe_angle hx hy
  rw [← Real.Angle.coe_sub] at this
  have e1 := Complex.arg_coe_angle_toReal_eq_arg (x / y)
  rw [this, Real.Angle.toReal_coe_eq_self_iff.mpr ⟨h1, h2⟩] at e1
  exact e1.symm

theorem wind_halfplane {k : ℕ} (z c : ℂ) (P : Fin k → ℂ) (hP : ∀ i, 0 < ((P i - z) * c).re) :
    wind z P = 0 := by
  have key : ∀ i, θ z (P i) (P (finRotate k i)) =
      arg ((P (finRotate k i) - z) * c) - arg ((P i - z) * c) := by
    intro i
    have hc : c ≠ 0 := by rintro rfl; simpa using hP i
    have ha : ∀ j, |arg ((P j - z) * c)| < Real.pi / 2 := fun j =>
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hP j))
    have hn : ∀ j, (P j - z) * c ≠ 0 := fun j h => by simpa [h] using hP j
    unfold θ
    rw [show (P (finRotate k i) - z) / (P i - z)
        = ((P (finRotate k i) - z) * c) / ((P i - z) * c) by
          rw [mul_div_mul_right _ _ hc]]
    have a1 := ha i; have a2 := ha (finRotate k i)
    rw [abs_lt] at a1 a2
    exact arg_div_eq_sub (hn _) (hn _) (by linarith) (by linarith)
  unfold wind
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate k) (fun i => arg ((P i - z) * c)), sub_self]

theorem isCompact_seg (u w : ℂ) : IsCompact (segment ℝ u w) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem slit_of_not_mem_seg {z u w : ℂ} (h : z ∉ segment ℝ u w) :
    (w - z) / (u - z) ∈ slitPlane := by
  have huz : u - z ≠ 0 := fun h' => h (by rw [sub_eq_zero.mp h']; exact left_mem_segment ℝ _ _)
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set r := ((w - z) / (u - z)).re
  have hq : (w - z) / (u - z) = (r : ℂ) := Complex.ext (by simp [r]) (by simp [him])
  have hw : w - z = r * (u - z) := by rw [← hq]; field_simp
  apply h
  refine ⟨-r / (1 - r), 1 / (1 - r), by
      apply div_nonneg <;> linarith, by apply div_nonneg <;> linarith, by
      have : (1 - r) ≠ 0 := by linarith
      field_simp; ring, ?_⟩
  have h1r : (1 - r : ℝ) ≠ 0 := by linarith
  have h1r' : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast h1r
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination hw

noncomputable def polySet {k : ℕ} (P : Fin k → ℂ) : Set ℂ :=
  ⋃ i, segment ℝ (P i) (P (finRotate k i))

theorem isClosed_polySet {k : ℕ} (P : Fin k → ℂ) : IsClosed (polySet P) :=
  isClosed_iUnion_of_finite fun _ => (isCompact_seg _ _).isClosed

theorem theta_continuousAt (u w z₀ : ℂ) (hs : z₀ ∉ segment ℝ u w) :
    ContinuousAt (fun z => θ z u w) z₀ := by
  have huz : u - z₀ ≠ 0 := fun h' => hs (by rw [← sub_eq_zero.mp h']; exact left_mem_segment ℝ _ _)
  have hc : ContinuousAt (fun z : ℂ => (w - z) / (u - z)) z₀ :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) huz
  exact ContinuousAt.comp (g := arg) (f := fun z : ℂ => (w - z) / (u - z))
    (Complex.continuousAt_arg (slit_of_not_mem_seg hs)) hc

theorem wind_continuousAt {k : ℕ} (P : Fin k → ℂ) (z₀ : ℂ) (h : z₀ ∉ polySet P) :
    ContinuousAt (fun z => wind z P) z₀ := by
  have : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ContinuousAt (fun z => θ z (P i) (P (finRotate k i))) z₀ := fun i _ =>
    theta_continuousAt _ _ _ fun h' => h (Set.mem_iUnion.mpr ⟨i, h'⟩)
  have := tendsto_finsetSum (Finset.univ : Finset (Fin k)) this
  exact this

theorem wind_eventually_eq {k : ℕ} (P : Fin k → ℂ) (z₀ : ℂ) (h : z₀ ∉ polySet P) :
    ∀ᶠ z in nhds z₀, wind z P = wind z₀ P := by
  have hP : ∀ z, z ∉ polySet P → ∀ i, P i ≠ z := fun z hz i h' =>
    hz (Set.mem_iUnion.mpr ⟨i, h' ▸ left_mem_segment ℝ _ _⟩)
  have h1 : ∀ᶠ z in nhds z₀, z ∉ polySet P := (isClosed_polySet P).isOpen_compl.mem_nhds h
  have h2 : ∀ᶠ z in nhds z₀, dist (wind z P) (wind z₀ P) < Real.pi :=
    (wind_continuousAt P z₀ h).eventually (Metric.ball_mem_nhds _ Real.pi_pos)
  filter_upwards [h1, h2] with z hz hd
  obtain ⟨n, hn⟩ := wind_int z P (hP z hz)
  obtain ⟨m, hm⟩ := wind_int z₀ P (hP z₀ h)
  rw [hn, hm, Real.dist_eq, ← sub_mul, abs_mul] at hd
  rw [hn, hm]
  have : (n : ℝ) = m := by
    by_contra hne
    have h3 : (1 : ℝ) ≤ |(n : ℝ) - m| := by
      have : n ≠ m := fun e => hne (by rw [e])
      have := Int.one_le_abs (sub_ne_zero.mpr this)
      exact_mod_cast this
    have h4 : |2 * Real.pi| = 2 * Real.pi := abs_of_pos (by positivity)
    rw [h4] at hd
    nlinarith [Real.pi_pos]
  rw [this]

theorem region_of_wind {k : ℕ} (P : Fin k → ℂ) (z0 : ℂ) (hz0 : z0 ∉ polySet P)
    (hw : wind z0 P ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ Bornology.IsBounded V ∧ z0 ∈ V ∧ Disjoint V (polySet P) ∧
      frontier V ⊆ polySet P := by
  set V := {z | z ∉ polySet P ∧ wind z P ≠ 0} with hV
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz1, hz2⟩
    filter_upwards [wind_eventually_eq P z hz1,
      (isClosed_polySet P).isOpen_compl.mem_nhds hz1] with z' h1 h2
    exact ⟨h2, h1 ▸ hz2⟩
  refine ⟨V, hVo, ?_, ⟨hz0, hw⟩, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨∑ i, ‖P i‖, ?_⟩
    rintro z ⟨-, hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    apply hz
    apply wind_halfplane z (-(starRingEnd ℂ) z)
    intro i
    have hi : ‖P i‖ ≤ ∑ j, ‖P j‖ :=
      Finset.single_le_sum (f := fun j => ‖P j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    have e : ((P i - z) * -(starRingEnd ℂ) z).re = ‖z‖ ^ 2 - (P i * (starRingEnd ℂ) z).re := by
      rw [sub_mul, mul_neg, mul_neg, sub_neg_eq_add, Complex.add_re, Complex.neg_re,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      norm_cast; ring
    rw [e]
    have : (P i * (starRingEnd ℂ) z).re ≤ ‖P i‖ * ‖z‖ := by
      calc (P i * (starRingEnd ℂ) z).re ≤ ‖P i * (starRingEnd ℂ) z‖ := Complex.re_le_norm _
        _ = ‖P i‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg z, norm_nonneg (P i)]
  · rw [Set.disjoint_left]; rintro z ⟨h, -⟩; exact h
  · intro z hz
    by_contra hzP
    rw [frontier, hVo.interior_eq] at hz
    obtain ⟨hcl, hnV⟩ := hz
    have hw0 : wind z P = 0 := by
      by_contra h; exact hnV ⟨hzP, h⟩
    rw [mem_closure_iff_frequently] at hcl
    have := wind_eventually_eq P z hzP
    obtain ⟨z', hz'V, hz'⟩ := (hcl.and_eventually this).exists
    exact hz'V.2 (hz'.trans hw0)

end W
section J

theorem jordan_of_loop (T : ℝ) (hT : 0 < T) (f : ℝ → ℂ) (hf : Continuous f) (hper : f 0 = f T)
    (hinj : Set.InjOn f (Set.Ico 0 T)) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = f '' Set.Ico 0 T := by
  have : Fact (0 < T) := ⟨hT⟩
  set L : AddCircle T → ℂ := AddCircle.liftIco T 0 f with hL
  have hLc : Continuous L := AddCircle.liftIco_zero_continuous hper hf.continuousOn
  have hLv : ∀ x ∈ Set.Ico 0 T, L x = f x := fun x hx => AddCircle.liftIco_zero_coe_apply hx
  have hLi : Function.Injective L := by
    intro a b hab
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico a
    obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico b
    rw [hLv x hx, hLv y hy] at hab
    rw [hinj hx hy hab]
  have hLr : Set.range L = f '' Set.Ico 0 T := by
    ext z; constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico a
      exact ⟨x, hx, (hLv x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hLv x hx⟩
  set h := AddCircle.homeomorphCircle hT.ne'
  refine ⟨L ∘ h.symm, hLc.comp h.symm.continuous, hLi.comp h.symm.injective, ?_⟩
  rw [Set.range_comp, h.symm.range_coe, Set.image_univ, hLr]

end J
section Poly

noncomputable def hat (u : ℝ) : ℝ := max 0 (1 - |u|)

theorem continuous_hat : Continuous hat := by unfold hat; fun_prop

noncomputable def poly {n : ℕ} (P : Fin (n + 1) → ℂ) (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 2), (hat (s - j) : ℂ) * P (Fin.ofNat (n + 1) j)

theorem continuous_poly {n : ℕ} (P : Fin (n + 1) → ℂ) : Continuous (poly P) := by
  unfold poly
  refine continuous_finsetSum _ fun j _ => ?_
  have := continuous_hat
  fun_prop

theorem hat_eq_zero {u : ℝ} (h : 1 ≤ |u|) : hat u = 0 := by
  unfold hat; simp; linarith

theorem idx_succ (n j : ℕ) : Fin.ofNat (n + 1) (j + 1) = Fin.ofNat (n + 1) j + 1 := by
  ext; simp [Fin.val_add, Nat.add_mod]

theorem poly_eq {n : ℕ} (P : Fin (n + 1) → ℂ) (j : ℕ) (hj : j ≤ n) (s : ℝ)
    (hs1 : (j : ℝ) ≤ s) (hs2 : s ≤ j + 1) :
    poly P s = P (Fin.ofNat (n + 1) j) + ((s - j : ℝ) : ℂ) * (P ((Fin.ofNat (n + 1) j) + 1) - P (Fin.ofNat (n + 1) j)) := by
  unfold poly
  rw [Finset.sum_eq_add_of_mem j (j + 1) (Finset.mem_range.mpr (by omega))
    (Finset.mem_range.mpr (by omega)) (by omega)]
  · have h1 : hat (s - j) = 1 - (s - j) := by
      unfold hat; rw [abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)
    have h2 : hat (s - (j + 1 : ℕ)) = s - j := by
      unfold hat; push_cast; rw [abs_of_nonpos (by linarith)]
      rw [max_eq_right (by linarith)]; ring
    rw [h1, h2, idx_succ]; push_cast; ring
  · intro c hc ⟨hc1, hc2⟩
    rw [hat_eq_zero, Complex.ofReal_zero, zero_mul]
    rcases Nat.lt_or_gt_of_ne hc1 with h | h
    · have : (c : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (j : ℝ) + 2 ≤ c := by
        have : j + 2 ≤ c := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith

theorem poly_per {n : ℕ} (P : Fin (n + 1) → ℂ) : poly P 0 = poly P (n + 1) := by
  rw [poly_eq P 0 (Nat.zero_le _) 0 (by simp) (by simp),
    poly_eq P n le_rfl (n + 1) (by simp) le_rfl]
  have : Fin.ofNat (n + 1) n + 1 = Fin.ofNat (n + 1) 0 := by
    rw [← idx_succ]; ext; simp
  rw [this]; push_cast; ring

theorem ofNat_val {n : ℕ} (i : Fin (n + 1)) : Fin.ofNat (n + 1) i.val = i := by
  ext; simp [Nat.mod_eq_of_lt i.isLt]

theorem poly_image {n : ℕ} (P : Fin (n + 1) → ℂ) :
    poly P '' Set.Ico 0 (n + 1) = polySet P := by
  unfold polySet
  simp_rw [finRotate_succ_apply]
  ext z; constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    set j := ⌊s⌋₊ with hj
    have hjs : (j : ℝ) ≤ s := Nat.floor_le hs0
    have hsj : s < j + 1 := Nat.lt_floor_add_one s
    have hjn : j ≤ n := by
      have : (j : ℝ) < n + 1 := lt_of_le_of_lt hjs hs1
      have : j < n + 1 := by exact_mod_cast this
      omega
    rw [poly_eq P j hjn s hjs hsj.le]
    refine Set.mem_iUnion.mpr ⟨Fin.ofNat (n + 1) j, ?_⟩
    rw [segment_eq_image]
    refine ⟨s - j, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [Complex.real_smul]; push_cast; ring
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [segment_eq_image] at hi
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hi
    have key : poly P (i.val + t) = (1 - t) • P i + t • P (i + 1) := by
      rw [poly_eq P i.val (by omega) _ (by linarith) (by linarith), ofNat_val]
      simp only [Complex.real_smul]; push_cast; ring
    by_cases hlt : (i.val : ℝ) + t < n + 1
    · exact ⟨i.val + t, ⟨by positivity, hlt⟩, key⟩
    · have : (i.val : ℝ) + t = n + 1 := by
        have : (i.val : ℝ) ≤ n := by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt)
        linarith
      refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      rw [poly_per, ← this, key]

end Poly
section Inj

def IsDir (d1 d2 : ℤ) : Prop :=
  (d1 = 1 ∧ d2 = 0) ∨ (d1 = -1 ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = 1) ∨ (d1 = 0 ∧ d2 = -1)

theorem edge_cases (m1 m2 d1 d2 e1 e2 : ℤ) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hd : IsDir d1 d2) (he : IsDir e1 e2)
    (h1 : (m1 : ℝ) = b * e1 - a * d1) (h2 : (m2 : ℝ) = b * e2 - a * d2) :
    (m1 = 0 ∧ m2 = 0 ∧ a = b) ∨ (m1 = -d1 ∧ m2 = -d2 ∧ m1 = e1 ∧ m2 = e2) := by
  unfold IsDir at hd he
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · push_cast at h1 h2
    have b1 : m1 < 2 := by
      have : (m1 : ℝ) < 2 := by linarith
      exact_mod_cast this
    have b2 : -2 < m1 := by
      have : (-2 : ℝ) < m1 := by linarith
      exact_mod_cast this
    have b3 : m2 < 2 := by
      have : (m2 : ℝ) < 2 := by linarith
      exact_mod_cast this
    have b4 : -2 < m2 := by
      have : (-2 : ℝ) < m2 := by linarith
      exact_mod_cast this
    interval_cases m1 <;> interval_cases m2 <;> simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_one, mul_zero, mul_neg, sub_zero, zero_sub, neg_neg] at h1 h2 <;>
    (first | (exfalso; linarith) | (left; exact ⟨rfl, rfl, by linarith⟩) | (right; norm_num))

noncomputable def pt (v : ℤ × ℤ) : ℂ := (v.1 : ℂ) + (v.2 : ℂ) * Complex.I

def IsStep (u v : ℤ × ℤ) : Prop := IsDir (v.1 - u.1) (v.2 - u.2)

theorem floor_data {n : ℕ} (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) (n + 1)) :
    ∃ j : ℕ, j ≤ n ∧ (j : ℝ) ≤ s ∧ s < j + 1 := by
  refine ⟨⌊s⌋₊, ?_, Nat.floor_le hs.1, Nat.lt_floor_add_one s⟩
  have : (⌊s⌋₊ : ℝ) < n + 1 := lt_of_le_of_lt (Nat.floor_le hs.1) hs.2
  have : ⌊s⌋₊ < n + 1 := by exact_mod_cast this
  omega

theorem ofNat_val_of_le {n j : ℕ} (h : j ≤ n) : (Fin.ofNat (n + 1) j).val = j := by
  simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)]

theorem poly_injOn (n : ℕ) (hn : 2 ≤ n) (g : Fin (n + 1) → ℤ × ℤ) (hg : Function.Injective g)
    (hs : ∀ i, IsStep (g i) (g (i + 1))) :
    Set.InjOn (poly (pt ∘ g)) (Set.Ico 0 (n + 1)) := by
  intro s hs' t ht' hst
  obtain ⟨j, hjn, hj1, hj2⟩ := floor_data s hs'
  obtain ⟨l, hln, hl1, hl2⟩ := floor_data t ht'
  rw [poly_eq _ j hjn s hj1 hj2.le, poly_eq _ l hln t hl1 hl2.le] at hst
  set i := Fin.ofNat (n + 1) j
  set i' := Fin.ofNat (n + 1) l
  have hre := congrArg Complex.re hst
  have him := congrArg Complex.im hst
  simp only [Function.comp, pt, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, Complex.sub_im] at hre him
  simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_mul, sub_self] at hre him
  have hE := edge_cases ((g i).1 - (g i').1) ((g i).2 - (g i').2)
    ((g (i + 1)).1 - (g i).1) ((g (i + 1)).2 - (g i).2)
    ((g (i' + 1)).1 - (g i').1) ((g (i' + 1)).2 - (g i').2) (s - j) (t - l)
    (by linarith) (by linarith) (by linarith) (by linarith) (hs i) (hs i')
    (by push_cast; linarith) (by push_cast; linarith)
  rcases hE with ⟨h1, h2, hab⟩ | ⟨h1, h2, h3, h4⟩
  · have : g i = g i' := Prod.ext (by omega) (by omega)
    have hii := hg this
    have : j = l := by
      have := congrArg Fin.val hii
      rwa [ofNat_val_of_le hjn, ofNat_val_of_le hln] at this
    subst this; linarith
  · have e1 : g i' = g (i + 1) := Prod.ext (by omega) (by omega)
    have e2 : g i = g (i' + 1) := Prod.ext (by omega) (by omega)
    have f1 := hg e1
    have f2 := hg e2
    rw [f1, add_assoc] at f2
    have h0 : (1 + 1 : Fin (n + 1)) = 0 := by
      have := congrArg (· - i) f2
      simpa using this.symm
    have := congrArg Fin.val h0
    rw [Fin.val_add, Fin.val_one', Fin.val_zero] at this
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1), Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 1)] at this
    omega

end Inj
section Comb
variable {V : Type*} [DecidableEq V]

def Bal (E : Finset (V × V)) : Prop :=
  ∀ v, (E.filter (fun e => e.1 = v)).card = (E.filter (fun e => e.2 = v)).card

theorem walk_exists (E : Finset (V × V)) (hE : Bal E) (e0 : V × V) (he0 : e0 ∈ E) :
    ∃ w : ℕ → V, ∀ k, (w k, w (k+1)) ∈ E := by
  classical
  have hout : ∀ v, (∃ e ∈ E, e.2 = v) → ∃ e ∈ E, e.1 = v := by
    rintro v ⟨e, he, hev⟩
    have : 0 < (E.filter (fun e => e.2 = v)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hev⟩⟩
    rw [← hE v] at this
    obtain ⟨e', he'⟩ := Finset.card_pos.mp this
    exact ⟨e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
  let nx : V → V := fun v => if h : ∃ e ∈ E, e.1 = v then (Classical.choose h).2 else v
  let w : ℕ → V := fun k => Nat.rec e0.1 (fun _ v => nx v) k
  have key : ∀ k, ∃ e ∈ E, e.1 = w k := by
    intro k; induction k with
    | zero => exact ⟨e0, he0, rfl⟩
    | succ k ih =>
      apply hout
      have hs := Classical.choose_spec ih
      refine ⟨Classical.choose ih, hs.1, ?_⟩
      show _ = nx (w k)
      simp only [nx, dif_pos ih]
  refine ⟨w, fun k => ?_⟩
  have hs := Classical.choose_spec (key k)
  have : (w k, w (k+1)) = Classical.choose (key k) := by
    show (w k, nx (w k)) = _
    simp only [nx, dif_pos (key k)]
    exact Prod.ext hs.2.symm rfl
  rw [this]; exact hs.1

theorem finRotate_val {k : ℕ} (t : Fin k) :
    (finRotate k t).val = if t.val + 1 = k then 0 else t.val + 1 := by
  cases k with
  | zero => exact t.elim0
  | succ m =>
    rw [coe_finRotate]
    by_cases h : t = Fin.last m
    · subst h; simp
    · have : t.val + 1 ≠ m + 1 := by
        intro h'; apply h; ext; simp; omega
      simp [h]; omega

theorem cycle_of_walk (E : Finset (V × V)) (w : ℕ → V) (hw : ∀ k, (w k, w (k+1)) ∈ E) :
    ∃ k, ∃ g : Fin k → V, 0 < k ∧ Function.Injective g ∧ ∀ t, (g t, g (finRotate k t)) ∈ E := by
  classical
  set T := E.image Prod.fst
  have hmaps : Set.MapsTo w (Finset.range (T.card + 1) : Set ℕ) (T : Set V) := fun k _ =>
    Finset.mem_image.mpr ⟨_, hw k, rfl⟩
  obtain ⟨a, -, b, -, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  have hP : ∃ j, ∃ i < j, w i = w j := by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact ⟨b, a, h, heq⟩
    · exact ⟨a, b, h, heq.symm⟩
  obtain ⟨i, hij, hwij⟩ := Nat.find_spec hP
  have hmin : ∀ b < Nat.find hP, ∀ a < b, w a ≠ w b :=
    fun b hb a ha h => Nat.find_min hP hb ⟨a, ha, h⟩
  refine ⟨Nat.find hP - i, fun t => w (i + t), by omega, ?_, ?_⟩
  · intro s t hst
    simp only at hst
    by_contra hne
    have hne' : s.val ≠ t.val := fun h => hne (Fin.ext h)
    have hs := s.isLt; have ht := t.isLt
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact hmin (i + t) (by omega) (i + s) (by omega) hst
    · exact hmin (i + s) (by omega) (i + t) (by omega) hst.symm
  · intro t
    have ht := t.isLt
    simp only
    rw [finRotate_val]
    split_ifs with h
    · have := hw (i + t)
      rwa [show i + t + 1 = Nat.find hP by omega, ← hwij] at this
    · exact hw (i + t)

theorem bal_sdiff (E : Finset (V × V)) (hE : Bal E) {k : ℕ} (g : Fin k → V)
    (hg : Function.Injective g) (hC : ∀ t, (g t, g (finRotate k t)) ∈ E) :
    Bal (E \ Finset.univ.image (fun t => (g t, g (finRotate k t)))) := by
  classical
  set C := Finset.univ.image (fun t => (g t, g (finRotate k t)))
  have hCE : C ⊆ E := by
    intro e he; obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he; exact hC t
  have hinj : Function.Injective (fun t => (g t, g (finRotate k t))) :=
    fun a b h => hg (congrArg Prod.fst h)
  intro v
  have h1 : ∀ q : V × V → Prop, ∀ _ : DecidablePred q,
      (E \ C).filter q = E.filter q \ C.filter q := by
    intro q _; ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [h1, h1, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hCE),
    Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hCE), hE v]
  congr 1
  simp only [C, Finset.filter_image]
  rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
  rw [Finset.card_filter, Finset.card_filter]
  exact (Equiv.sum_comp (finRotate k) (fun t => if g t = v then 1 else 0)).symm

theorem cyc_decomp (f : V × V → ℝ) : ∀ (N : ℕ) (E : Finset (V × V)), E.card ≤ N → Bal E →
    ∑ e ∈ E, f e ≠ 0 →
    ∃ k, ∃ g : Fin k → V, Function.Injective g ∧ (∀ t, (g t, g (finRotate k t)) ∈ E) ∧
      ∑ t, f (g t, g (finRotate k t)) ≠ 0 := by
  classical
  intro N
  induction N with
  | zero =>
    intro E hc _ hs
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hc)] at hs; simp at hs
  | succ N ih =>
    intro E hc hb hs
    obtain ⟨e0, he0⟩ : E.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h] at hs; simp at hs
    obtain ⟨w, hw⟩ := walk_exists E hb e0 he0
    obtain ⟨k, g, hk, hg, hC⟩ := cycle_of_walk E w hw
    set C := Finset.univ.image (fun t => (g t, g (finRotate k t)))
    have hCE : C ⊆ E := by
      intro e he; obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he; exact hC t
    have hinj : Function.Injective (fun t => (g t, g (finRotate k t))) :=
      fun a b h => hg (congrArg Prod.fst h)
    by_cases hz : ∑ t, f (g t, g (finRotate k t)) = 0
    · have hsC : ∑ e ∈ C, f e = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]; exact hz
      rw [← Finset.sum_sdiff hCE, hsC, add_zero] at hs
      have hcard : (E \ C).card ≤ N := by
        rw [Finset.card_sdiff_of_subset hCE, Finset.card_image_of_injective _ hinj]
        simp; omega
      obtain ⟨k', g', hg', hC', hs'⟩ := ih (E \ C) hcard (bal_sdiff E hb g hg hC) hs
      exact ⟨k', g', hg', fun t => (Finset.mem_sdiff.mp (hC' t)).1, hs'⟩
    · exact ⟨k, g, hg, hC, hz⟩

end Comb
section Grid
open Complex

def cellS (m : ℤ × ℤ) : Set ℂ :=
  {z | (m.1 : ℝ) ≤ z.re ∧ z.re ≤ m.1 + 1 ∧ (m.2 : ℝ) ≤ z.im ∧ z.im ≤ m.2 + 1}

def leftC (e : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  ((e.1.1 + e.2.1 - 1 - (e.2.2 - e.1.2)) / 2, (e.1.2 + e.2.2 - 1 + (e.2.1 - e.1.1)) / 2)

def rightC (e : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ := leftC e.swap

def corner (m : ℤ × ℤ) (s : Fin 4) : ℤ × ℤ :=
  ![m, (m.1 + 1, m.2), (m.1 + 1, m.2 + 1), (m.1, m.2 + 1)] s

def edgeC (m : ℤ × ℤ) (s : Fin 4) : (ℤ × ℤ) × (ℤ × ℤ) := (corner m s, corner m (s + 1))

theorem dir_cases {u v : ℤ × ℤ} (h : IsStep u v) :
    v = (u.1 + 1, u.2) ∨ v = (u.1 - 1, u.2) ∨ v = (u.1, u.2 + 1) ∨ v = (u.1, u.2 - 1) := by
  unfold IsStep IsDir at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; ext <;> simp <;> omega
  · right; left; ext <;> simp <;> omega
  · right; right; left; ext <;> simp <;> omega
  · right; right; right; ext <;> simp <;> omega

theorem leftC_edgeC (m : ℤ × ℤ) (s : Fin 4) : leftC (edgeC m s) = m := by
  fin_cases s <;> simp [leftC, edgeC, corner] <;> ext <;> simp <;> omega

theorem step_edgeC (m : ℤ × ℤ) (s : Fin 4) : IsStep (edgeC m s).1 (edgeC m s).2 := by
  fin_cases s <;> simp [IsStep, IsDir, edgeC, corner]

theorem edgeC_of_step (e : (ℤ × ℤ) × (ℤ × ℤ)) (h : IsStep e.1 e.2) :
    ∃ s, edgeC (leftC e) s = e := by
  obtain ⟨u, v⟩ := e
  simp only at h
  rcases dir_cases h with rfl | rfl | rfl | rfl
  · refine ⟨0, ?_⟩; simp [edgeC, corner, leftC]; refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩ <;> (try simp only) <;> omega
  · refine ⟨2, ?_⟩; simp [edgeC, corner, leftC]; refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩ <;> (try simp only) <;> omega
  · refine ⟨1, ?_⟩; simp [edgeC, corner, leftC]; refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩ <;> (try simp only) <;> omega
  · refine ⟨3, ?_⟩; simp [edgeC, corner, leftC]; refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩ <;> (try simp only) <;> omega

theorem edgeC_inj {m m' : ℤ × ℤ} {s s' : Fin 4} (h : edgeC m s = edgeC m' s') : m = m' ∧ s = s' := by
  have hm : m = m' := by rw [← leftC_edgeC m s, h, leftC_edgeC]
  subst hm
  refine ⟨rfl, ?_⟩
  fin_cases s <;> fin_cases s' <;> simp [edgeC, corner] at h ⊢ <;>
    · obtain ⟨h1, h2⟩ := h
      have := congrArg Prod.snd h1; have := congrArg Prod.fst h2; simp at *

end Grid
section Grid2
open Complex

theorem lcv (a b c d x y : ℤ) (h1 : 2 * x = a + c - 1 - (d - b)) (h2 : 2 * y = b + d - 1 + (c - a)) :
    leftC ((a, b), (c, d)) = (x, y) := by
  simp only [leftC, Prod.mk.injEq]; constructor <;> omega

def nb (v : ℤ × ℤ) (s : Fin 4) : ℤ × ℤ :=
  ![(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)] s

theorem nb_inj (v : ℤ × ℤ) : Function.Injective (nb v) := by
  intro s t h
  fin_cases s <;> fin_cases t <;> simp [nb] at h ⊢ <;> omega

theorem step_nb (v : ℤ × ℤ) (s : Fin 4) : IsStep v (nb v s) := by
  fin_cases s <;> simp [IsStep, IsDir, nb]

theorem step_nb' (v : ℤ × ℤ) (s : Fin 4) : IsStep (nb v s) v := by
  fin_cases s <;> simp [IsStep, IsDir, nb]

theorem nb_of_step {u v : ℤ × ℤ} (h : IsStep u v) : ∃ s, nb u s = v := by
  rcases dir_cases h with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

theorem nb_of_step' {u v : ℤ × ℤ} (h : IsStep u v) : ∃ s, nb v s = u := by
  rcases dir_cases h with rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [nb]⟩
  · exact ⟨0, by simp [nb]⟩
  · exact ⟨3, by simp [nb]⟩
  · exact ⟨2, by simp [nb]⟩

def Fset (S : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (S ×ˢ (Finset.univ : Finset (Fin 4))).image (fun x => edgeC x.1 x.2)

def Eset (S : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (Fset S).filter (fun e => rightC e ∉ S)

theorem mem_Fset (S : Finset (ℤ × ℤ)) (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    e ∈ Fset S ↔ IsStep e.1 e.2 ∧ leftC e ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨m, s⟩, hm, rfl⟩ := Finset.mem_image.mp h
    refine ⟨step_edgeC m s, ?_⟩
    rw [leftC_edgeC]; exact (Finset.mem_product.mp hm).1
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs⟩ := edgeC_of_step e h1
    exact Finset.mem_image.mpr ⟨(leftC e, s), Finset.mem_product.mpr ⟨h2, Finset.mem_univ _⟩, hs⟩

theorem mem_Eset (S : Finset (ℤ × ℤ)) (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    e ∈ Eset S ↔ IsStep e.1 e.2 ∧ leftC e ∈ S ∧ rightC e ∉ S := by
  simp only [Eset, Finset.mem_filter, mem_Fset, and_assoc]

theorem bal_Eset (S : Finset (ℤ × ℤ)) : Bal (Eset S) := by
  intro v
  have hout : (Eset S).filter (fun e => e.1 = v) =
      (Finset.univ.image (fun s => (v, nb v s))).filter
        (fun e => leftC e ∈ S ∧ rightC e ∉ S) := by
    ext e
    simp only [Finset.mem_filter, mem_Eset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
      obtain ⟨s, hs⟩ := nb_of_step h1
      exact ⟨⟨s, by rw [hs]⟩, h2, h3⟩
    · rintro ⟨⟨s, rfl⟩, h2, h3⟩
      exact ⟨⟨step_nb v s, h2, h3⟩, rfl⟩
  have hin : (Eset S).filter (fun e => e.2 = v) =
      (Finset.univ.image (fun s => (nb v s, v))).filter
        (fun e => leftC e ∈ S ∧ rightC e ∉ S) := by
    ext e
    simp only [Finset.mem_filter, mem_Eset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
      obtain ⟨s, hs⟩ := nb_of_step' h1
      exact ⟨⟨s, by rw [hs]⟩, h2, h3⟩
    · rintro ⟨⟨s, rfl⟩, h2, h3⟩
      exact ⟨⟨step_nb' v s, h2, h3⟩, rfl⟩
  rw [hout, hin, Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ (fun a b h => nb_inj v (congrArg Prod.snd h)),
    Finset.card_image_of_injective _ (fun a b h => nb_inj v (congrArg Prod.fst h)),
    Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_four]
  obtain ⟨a, b⟩ := v
  have e1 := lcv a b (a+1) b a b (by ring) (by ring)
  have e2 := lcv (a+1) b a b a (b-1) (by ring) (by ring)
  have e3 := lcv a b (a-1) b (a-1) (b-1) (by ring) (by ring)
  have e4 := lcv (a-1) b a b (a-1) b (by ring) (by ring)
  have e5 := lcv a b a (b+1) (a-1) b (by ring) (by ring)
  have e6 := lcv a (b+1) a b a b (by ring) (by ring)
  have e7 := lcv a b a (b-1) a (b-1) (by ring) (by ring)
  have e8 := lcv a (b-1) a b (a-1) (b-1) (by ring) (by ring)
  simp [nb, rightC, e1, e2, e3, e4, e5, e6, e7, e8]
  by_cases h1 : (a, b) ∈ S <;> by_cases h2 : (a - 1, b) ∈ S <;>
    by_cases h3 : (a - 1, b - 1) ∈ S <;> by_cases h4 : (a, b - 1) ∈ S <;> simp [h1, h2, h3, h4]

end Grid2
section Grid3
open Complex

noncomputable def p0 : ℂ := ⟨1/2, 1/2⟩

theorem step_symm {u v : ℤ × ℤ} (h : IsStep u v) : IsStep v u := by
  unfold IsStep IsDir at *; omega

theorem step_ne {u v : ℤ × ℤ} (h : IsStep u v) : u ≠ v := by
  rintro rfl; unfold IsStep IsDir at h; omega

theorem seg_cells {u v : ℤ × ℤ} (h : IsStep u v) {z : ℂ} (hz : z ∈ segment ℝ (pt u) (pt v)) :
    z ∈ cellS (leftC (u, v)) ∧ z ∈ cellS (rightC (u, v)) := by
  obtain ⟨a, b⟩ := u
  rw [segment_eq_image] at hz
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
  simp only [rightC, Prod.swap]
  rcases dir_cases h with rfl | rfl | rfl | rfl
  · rw [lcv a b (a+1) b a b (by ring) (by ring), lcv (a+1) b a b a (b-1) (by ring) (by ring)]
    simp only [cellS, pt, Set.mem_ofPred_eq]; simp; push_cast
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> nlinarith
  · rw [lcv a b (a-1) b (a-1) (b-1) (by ring) (by ring), lcv (a-1) b a b (a-1) b (by ring) (by ring)]
    simp only [cellS, pt, Set.mem_ofPred_eq]; simp; push_cast
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> nlinarith
  · rw [lcv a b a (b+1) (a-1) b (by ring) (by ring), lcv a (b+1) a b a b (by ring) (by ring)]
    simp only [cellS, pt, Set.mem_ofPred_eq]; simp; push_cast
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> nlinarith
  · rw [lcv a b a (b-1) a (b-1) (by ring) (by ring), lcv a (b-1) a b (a-1) (b-1) (by ring) (by ring)]
    simp only [cellS, pt, Set.mem_ofPred_eq]; simp; push_cast
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> nlinarith

theorem left_ne_right {u v : ℤ × ℤ} (h : IsStep u v) : leftC (u, v) ≠ rightC (u, v) := by
  obtain ⟨a, b⟩ := u
  simp only [rightC, Prod.swap]
  rcases dir_cases h with rfl | rfl | rfl | rfl
  · rw [lcv a b (a+1) b a b (by ring) (by ring), lcv (a+1) b a b a (b-1) (by ring) (by ring)]; simp <;> omega
  · rw [lcv a b (a-1) b (a-1) (b-1) (by ring) (by ring), lcv (a-1) b a b (a-1) b (by ring) (by ring)]; simp <;> omega
  · rw [lcv a b a (b+1) (a-1) b (by ring) (by ring), lcv a (b+1) a b a b (by ring) (by ring)]; simp <;> omega
  · rw [lcv a b a (b-1) a (b-1) (by ring) (by ring), lcv a (b-1) a b (a-1) (b-1) (by ring) (by ring)]; simp <;> omega

theorem p0_cell {m : ℤ × ℤ} (h : p0 ∈ cellS m) : m = (0, 0) := by
  simp only [cellS, p0, Set.mem_ofPred_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 : m.1 < 1 := by
    have : (m.1 : ℝ) < 1 := by linarith
    exact_mod_cast this
  have a2 : -1 < m.1 := by
    have : (-1 : ℝ) < m.1 := by linarith
    exact_mod_cast this
  have a3 : m.2 < 1 := by
    have : (m.2 : ℝ) < 1 := by linarith
    exact_mod_cast this
  have a4 : -1 < m.2 := by
    have : (-1 : ℝ) < m.2 := by linarith
    exact_mod_cast this
  ext <;> simp <;> omega

theorem p0_not_seg {u v : ℤ × ℤ} (h : IsStep u v) : p0 ∉ segment ℝ (pt u) (pt v) := by
  intro hp
  obtain ⟨h1, h2⟩ := seg_cells h hp
  exact left_ne_right h ((p0_cell h1).trans (p0_cell h2).symm)

theorem theta_swap {z u w : ℂ} (h : z ∉ segment ℝ u w) : θ z u w + θ z w u = 0 := by
  have hs := slit_of_not_mem_seg h
  unfold θ
  rw [show (u - z) / (w - z) = ((w - z) / (u - z))⁻¹ from (inv_div _ _).symm,
    Complex.arg_inv, if_neg (Complex.slitPlane_arg_ne_pi hs)]
  ring

theorem cell_dist {m : ℤ × ℤ} {z w : ℂ} (hz : z ∈ cellS m) (hw : w ∈ cellS m) : dist z w ≤ 2 := by
  simp only [cellS, Set.mem_ofPred_eq] at hz hw
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  have e1 : |z.re - w.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e2 : |z.im - w.im| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

end Grid3
section Grid4
open Complex

theorem sq_wind (m : ℤ × ℤ) :
    wind p0 (fun s : Fin 4 => pt (corner m s)) = if m = (0, 0) then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm
    have key : ∀ s : Fin 4, θ p0 (pt (corner (0, 0) s)) (pt (corner (0, 0) (finRotate 4 s))) =
        Real.pi / 2 := by
      intro s
      unfold θ
      rw [← Complex.arg_I]; congr 1
      have hne : pt (corner (0, 0) s) - p0 ≠ 0 := by
        fin_cases s <;> simp [corner, pt, p0, Complex.ext_iff] <;> norm_num
      rw [div_eq_iff hne]
      fin_cases s <;> simp [corner, pt, p0, Complex.ext_iff, finRotate_succ_apply] <;> norm_num
    unfold wind
    simp_rw [key]
    simp; ring
  · apply wind_halfplane p0 (if 1 ≤ m.1 then 1 else if m.1 ≤ -1 then -1 else
      if 1 ≤ m.2 then -I else I)
    intro s
    have hm' : m.1 ≠ 0 ∨ m.2 ≠ 0 := by
      by_contra h; push Not at h; exact hm (Prod.ext h.1 h.2)
    by_cases c1 : 1 ≤ m.1
    · have : (1 : ℝ) ≤ m.1 := by exact_mod_cast c1
      fin_cases s <;> simp [c1, corner, pt, p0] <;> linarith
    by_cases c2 : m.1 ≤ -1
    · have : (m.1 : ℝ) ≤ -1 := by exact_mod_cast c2
      fin_cases s <;> simp [c1, c2, corner, pt, p0] <;> linarith
    have h0 : m.1 = 0 := by omega
    by_cases c3 : 1 ≤ m.2
    · have : (1 : ℝ) ≤ m.2 := by exact_mod_cast c3
      fin_cases s <;> simp [c1, c2, c3, corner, pt, p0] <;> linarith
    · have c4 : m.2 ≤ -1 := by omega
      have : (m.2 : ℝ) ≤ -1 := by exact_mod_cast c4
      fin_cases s <;> simp [c1, c2, c3, corner, pt, p0] <;> linarith

noncomputable def fθ (e : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ := θ p0 (pt e.1) (pt e.2)

theorem sum_Fset (S : Finset (ℤ × ℤ)) :
    ∑ e ∈ Fset S, fθ e = ∑ m ∈ S, wind p0 (fun s : Fin 4 => pt (corner m s)) := by
  unfold Fset
  rw [Finset.sum_image (fun x _ y _ h => Prod.ext (edgeC_inj h).1 (edgeC_inj h).2),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold wind fθ edgeC
  simp [finRotate_succ_apply]

theorem sum_Eset (S : Finset (ℤ × ℤ)) (h0 : (0, 0) ∈ S) :
    ∑ e ∈ Eset S, fθ e = 2 * Real.pi := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Fset S) (fun e => rightC e ∉ S) fθ
  have hI : ∑ e ∈ (Fset S).filter (fun e => ¬ rightC e ∉ S), fθ e = 0 := by
    refine Finset.sum_involution (fun e _ => e.swap) ?_ ?_ ?_ ?_
    · intro e he
      have hs := ((mem_Fset S e).mp (Finset.mem_filter.mp he).1).1
      exact theta_swap (p0_not_seg hs)
    · intro e he _ heq
      have hs := ((mem_Fset S e).mp (Finset.mem_filter.mp he).1).1
      apply step_ne hs
      have := congrArg Prod.fst heq
      simpa using this.symm
    · intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨hs, hl⟩ := (mem_Fset S e).mp he1
      refine Finset.mem_filter.mpr ⟨(mem_Fset S _).mpr ⟨step_symm hs, ?_⟩, ?_⟩
      · push Not at he2; exact he2
      · simp only [rightC, Prod.swap_swap]; simpa using hl
    · intro e _; simp
  rw [hI, add_zero] at hsplit
  unfold Eset
  rw [hsplit, sum_Fset, Finset.sum_eq_single (0, 0)]
  · rw [sq_wind]; simp
  · intro m _ hm; rw [sq_wind, if_neg hm]
  · intro h; exact absurd h0 h

end Grid4
section Grid5
open Complex

theorem grid_core (A G : Set ℂ) (hA : IsCompact A) (hAG : ∀ a ∈ A, ∀ z, dist a z ≤ 2 → z ∉ G)
    (hp : p0 ∈ A) :
    ∃ n, 2 ≤ n ∧ ∃ g : Fin (n + 1) → ℤ × ℤ, Function.Injective g ∧
      (∀ i, IsStep (g i) (g (i + 1))) ∧ wind p0 (pt ∘ g) ≠ 0 ∧
      Disjoint (polySet (pt ∘ g)) (A ∪ G) := by
  classical
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
  set N : ℤ := ⌈R⌉ + 1
  set S : Finset (ℤ × ℤ) := ((Finset.Icc (-N) N) ×ˢ (Finset.Icc (-N) N)).filter
    (fun m => (cellS m ∩ A).Nonempty) with hSdef
  have hS : ∀ m, m ∈ S ↔ (cellS m ∩ A).Nonempty := by
    intro m
    simp only [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨z, ⟨h1, h2, h3, h4⟩, hzA⟩ := h
      have hz : ‖z‖ ≤ R := by simpa using hR hzA
      have hre := Complex.abs_re_le_norm z
      have him := Complex.abs_im_le_norm z
      rw [abs_le] at hre him
      have hc := Int.le_ceil R
      have b1 : (m.1 : ℝ) ≤ ⌈R⌉ := by linarith
      have b2 : (-(⌈R⌉ : ℝ) - 1) ≤ m.1 := by linarith
      have b3 : (m.2 : ℝ) ≤ ⌈R⌉ := by linarith
      have b4 : (-(⌈R⌉ : ℝ) - 1) ≤ m.2 := by linarith
      have c1 : m.1 ≤ ⌈R⌉ := by exact_mod_cast b1
      have c2 : -⌈R⌉ - 1 ≤ m.1 := by exact_mod_cast b2
      have c3 : m.2 ≤ ⌈R⌉ := by exact_mod_cast b3
      have c4 : -⌈R⌉ - 1 ≤ m.2 := by exact_mod_cast b4
      omega
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ S := by
    rw [hS]; refine ⟨p0, ?_, hp⟩
    simp only [cellS, p0, Set.mem_ofPred_eq]; norm_num
  have hpos : ∑ e ∈ Eset S, fθ e ≠ 0 := by
    rw [sum_Eset S h0]; positivity
  obtain ⟨k, g, hg, hC, hsum⟩ := cyc_decomp fθ _ (Eset S) le_rfl (bal_Eset S) hpos
  have hst : ∀ t, IsStep (g t) (g (finRotate k t)) := fun t => ((mem_Eset S _).mp (hC t)).1
  have hdisj : ∀ t, Disjoint (segment ℝ (pt (g t)) (pt (g (finRotate k t)))) (A ∪ G) := by
    intro t
    obtain ⟨hs, hl, hr⟩ := (mem_Eset S _).mp (hC t)
    rw [Set.disjoint_left]
    intro z hz hzAG
    obtain ⟨hzl, hzr⟩ := seg_cells hs hz
    rcases hzAG with hzA | hzG
    · exact hr ((hS _).mpr ⟨z, hzr, hzA⟩)
    · obtain ⟨a, hal, haA⟩ := (hS _).mp hl
      exact hAG a haA z (cell_dist hal hzl) hzG
  rcases k with _ | _ | _ | n
  · simp at hsum
  · exact absurd (by simpa [finRotate_one] using hst 0) (step_ne (hst 0))
  · exfalso; apply hsum
    rw [Fin.sum_univ_two]
    have e0 : finRotate 2 0 = 1 := rfl
    have e1 : finRotate 2 1 = 0 := rfl
    rw [e0, e1]
    exact theta_swap (p0_not_seg (hst 0))
  · refine ⟨n + 2, by omega, g, hg, fun i => ?_, ?_, ?_⟩
    · have := hst i; rwa [finRotate_succ_apply] at this
    · exact hsum
    · unfold polySet
      rw [Set.disjoint_iUnion_left]
      intro i
      exact hdisj i

end Grid5
noncomputable def cplxE2 : ℂ ≃ₗᵢ[ℝ] E2 :=
  Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)

theorem round_case (F : Set E2) (p : E2) (r : ℝ) (hr : 0 < r)
    (hF : Disjoint (Metric.sphere p r) F) :
    ∃ γ : Circle → E2, Continuous γ ∧ Function.Injective γ ∧ Disjoint (Set.range γ) F ∧
      ∃ V : Set E2, IsOpen V ∧ Bornology.IsBounded V ∧ p ∈ V ∧ Disjoint V (Set.range γ) ∧
        frontier V ⊆ Set.range γ := by
  have hrange : Set.range (fun t : Circle => p + cplxE2 ((r : ℂ) * (t : ℂ))) = Metric.sphere p r := by
    ext z; constructor
    · rintro ⟨t, rfl⟩
      simp [cplxE2, abs_of_pos hr, Circle.norm_coe]
    · intro hz
      have hz' : ‖z - p‖ = r := by simpa [dist_eq_norm] using hz
      have hn : ‖cplxE2.symm (z - p) / r‖ = 1 := by
        rw [norm_div, LinearIsometryEquiv.norm_map, hz']; simp [abs_of_pos hr, hr.ne']
      refine ⟨⟨cplxE2.symm (z - p) / r, by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
        exact hn⟩, ?_⟩
      simp only
      rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
      simp
  refine ⟨fun t => p + cplxE2 ((r : ℂ) * (t : ℂ)), by fun_prop, ?_, ?_, Metric.ball p r,
    Metric.isOpen_ball, Metric.isBounded_ball, Metric.mem_ball_self hr, ?_, ?_⟩
  · intro a b hab
    simp only [add_right_inj, LinearIsometryEquiv.map_eq_iff (e := cplxE2)] at hab
    have := mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) hab
    exact Subtype.ext this
  · rw [hrange]; exact hF
  · rw [hrange, Set.disjoint_left]; intro z hz hz'
    simp only [Metric.mem_ball, Metric.mem_sphere] at hz hz'; linarith
  · rw [hrange, frontier_ball p hr.ne']

theorem planar_core (A G : Set E2) (hA : IsCompact A) (hG : IsClosed G) (hAG : Disjoint A G)
    (p : E2) (hp : p ∈ A) :
    ∃ γ : Circle → E2, Continuous γ ∧ Function.Injective γ ∧ Disjoint (Set.range γ) (A ∪ G) ∧
      ∃ V : Set E2, IsOpen V ∧ Bornology.IsBounded V ∧ p ∈ V ∧ Disjoint V (Set.range γ) ∧
        frontier V ⊆ Set.range γ := by
  obtain ⟨r, hr, hrd⟩ := Metric.exists_pos_forall_lt_edist hA hG hAG
  have hrd' : ∀ x ∈ A, ∀ y ∈ G, (r : ℝ) < dist x y := by
    intro x hx y hy
    have := hrd x hx y hy
    rw [edist_nndist, ENNReal.coe_lt_coe] at this
    rw [← coe_nndist]; exact_mod_cast this
  set δ : ℝ := (r : ℝ) / 4 with hδ
  have hδp : 0 < δ := by positivity
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδp.ne'
  set p' : ℂ := cplxE2.symm p
  let h : ℂ ≃ₜ E2 :=
    { toFun := fun w => cplxE2 ((δ : ℂ) * (w - p0) + p')
      invFun := fun z => (cplxE2.symm z - p') / (δ : ℂ) + p0
      left_inv := fun w => by simp only [LinearIsometryEquiv.symm_apply_apply]; field_simp; ring
      right_inv := fun z => by
        simp only
        rw [show (δ : ℂ) * ((cplxE2.symm z - p') / (δ : ℂ) + p0 - p0) + p'
          = cplxE2.symm z by field_simp; ring]
        simp
      continuous_toFun := by
        have := cplxE2.continuous; fun_prop
      continuous_invFun := by
        have := cplxE2.symm.continuous; fun_prop }
  have hh : ∀ w, h w = cplxE2 ((δ : ℂ) * (w - p0) + p') := fun w => rfl
  have hdist : ∀ a z, dist (h a) (h z) = δ * dist a z := by
    intro a z
    rw [hh, hh, LinearIsometryEquiv.dist_map, dist_eq_norm, dist_eq_norm,
      show (δ : ℂ) * (a - p0) + p' - ((δ : ℂ) * (z - p0) + p') = (δ : ℂ) * (a - z)
        by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδp]
  set A' := h ⁻¹' A
  set G' := h ⁻¹' G
  have hA' : IsCompact A' := h.isCompact_preimage.mpr hA
  have hAG' : ∀ a ∈ A', ∀ z, dist a z ≤ 2 → z ∉ G' := by
    intro a ha z hz hzG
    have := hrd' _ ha _ hzG
    rw [hdist] at this
    have : δ * dist a z ≤ δ * 2 := mul_le_mul_of_nonneg_left hz hδp.le
    linarith
  have hp0 : p0 ∈ A' := by
    show h p0 ∈ A
    rw [hh]; simp [p']; exact hp
  obtain ⟨n, hn, g, hg, hs, hw, hd⟩ := grid_core A' G' hA' hAG' hp0
  set P := pt ∘ g
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨γ0, hγc, hγi, hγr⟩ := jordan_of_loop ((n : ℝ) + 1) hn1 (poly P) (continuous_poly P)
    (poly_per P) (poly_injOn n hn g hg hs)
  rw [poly_image] at hγr
  have hp0P : p0 ∉ polySet P := fun h' =>
    Set.disjoint_left.mp hd h' (Or.inl hp0)
  obtain ⟨V0, hVo, hVb, hpV, hVd, hVf⟩ := region_of_wind P p0 hp0P hw
  refine ⟨h ∘ γ0, h.continuous.comp hγc, h.injective.comp hγi, ?_, h '' V0,
    h.isOpenMap _ hVo, ?_, ⟨_, hpV, ?_⟩, ?_, ?_⟩
  · rw [Set.range_comp, hγr, Set.disjoint_left]
    rintro _ ⟨w, hw', rfl⟩ hAG''
    exact Set.disjoint_left.mp hd hw' hAG''
  · exact ((hVb.isCompact_closure.image h.continuous).isBounded).subset
      (Set.image_mono subset_closure)
  · rw [hh]; simp [p']
  · rw [Set.range_comp, hγr]
    exact (Set.disjoint_image_iff h.injective).mpr hVd
  · rw [← h.image_frontier, Set.range_comp, hγr]
    exact Set.image_mono hVf

instance fact3 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

theorem sphere_core (K A : Set S2) (hA : IsClosed A) (hB : IsClosed (K \ A)) (hAK : A ⊆ K)
    (x y : S2) (hx : x ∈ A) (hyK : y ∈ K) (hyA : y ∉ A) :
    ∃ C : Set S2, IsJordanCurve C ∧ C ⊆ Kᶜ ∧ Separates C x y := by
  set φ := stereographic' 2 y with hφ
  have hsrc : φ.source = {y}ᶜ := stereographic'_source y
  have htgt : φ.target = Set.univ := stereographic'_target y
  have hsymm : Continuous φ.symm := by
    rw [← continuousOn_univ, ← htgt]; exact φ.continuousOn_symm
  have hAsrc : A ⊆ φ.source := by
    rw [hsrc]; intro a ha hay; exact hyA (by simpa using hay ▸ ha)
  have hAc : IsCompact (φ '' A) :=
    hA.isCompact.image_of_continuousOn (φ.continuousOn.mono hAsrc)
  have hGc : IsClosed (φ.symm ⁻¹' (K \ A)) := hB.preimage hsymm
  have hdisj : Disjoint (φ '' A) (φ.symm ⁻¹' (K \ A)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hb
    rw [Set.mem_preimage, φ.left_inv (hAsrc ha)] at hb
    exact hb.2 ha
  obtain ⟨γ, hγc, hγi, hγd, V, hVo, hVb, hpV, hVd, hVf⟩ :=
    planar_core _ _ hAc hGc hdisj (φ x) ⟨x, hx, rfl⟩
  have hri : ∀ z, φ (φ.symm z) = z := fun z => φ.right_inv (htgt ▸ Set.mem_univ z)
  have hny : ∀ z, φ.symm z ≠ y := by
    intro z h
    have := φ.map_target (htgt ▸ Set.mem_univ z)
    rw [hsrc, h] at this; exact this rfl
  have hCK : Set.range (φ.symm ∘ γ) ⊆ Kᶜ := by
    rintro _ ⟨t, rfl⟩ hK
    by_cases hA' : φ.symm (γ t) ∈ A
    · exact Set.disjoint_left.mp hγd ⟨t, rfl⟩ (Or.inl ⟨_, hA', hri _⟩)
    · exact Set.disjoint_left.mp hγd ⟨t, rfl⟩ (Or.inr ⟨hK, hA'⟩)
  refine ⟨Set.range (φ.symm ∘ γ), ⟨φ.symm ∘ γ, hsymm.comp hγc, ?_, rfl⟩, hCK, ?_⟩
  · intro a b hab
    apply hγi
    have := congrArg φ hab
    simpa [hri] using this
  have hclc : IsCompact (closure V) := hVb.isCompact_closure
  refine sep_of_cover _ (φ.symm '' V) (φ.symm '' closure V)ᶜ x y
    (φ.symm.isOpen_image_of_subset_source hVo (by simp [htgt]))
    (hclc.image hsymm).isClosed.isOpen_compl ?_ ?_ ?_ ?_
    (fun h => hCK h (hAK hx)) (fun h => hCK h hyK)
  · rw [Set.disjoint_compl_right_iff_subset]
    exact Set.image_mono subset_closure
  · intro w hw
    by_cases h1 : w ∈ φ.symm '' closure V
    · left
      obtain ⟨z, hz, rfl⟩ := h1
      by_cases hzV : z ∈ V
      · exact ⟨z, hzV, rfl⟩
      · exfalso
        have : z ∈ frontier V := ⟨hz, by rwa [hVo.interior_eq]⟩
        obtain ⟨t, ht⟩ := hVf this
        exact hw ⟨t, by simp [ht]⟩
    · right; exact h1
  · exact ⟨φ x, hpV, φ.left_inv (hAsrc hx)⟩
  · rintro ⟨z, -, hz⟩; exact hny z hz

end OMA.S_mo_430056

theorem OMA.solution : type_of% @OMA.S_mo_430056.main := by
  intro n D hD x y hx hy
  constructor
  · rintro h ⟨C, -, hC, hs⟩
    exact OMA.S_mo_430056.easy_dir _ C x y hx hy h hC hs
  · intro hno
    by_contra hne
    obtain ⟨A, hA, hB, hAK, hxA, hyA⟩ := OMA.S_mo_430056.clopen_split _
      (isOpen_iUnion fun i => isOpen_interior).isClosed_compl x y hx hy hne
    obtain ⟨C, hJ, hCK, hs⟩ := OMA.S_mo_430056.sphere_core _ A hA hB hAK x y hxA hy hyA
    exact hno ⟨C, hJ, by simpa using hCK, hs⟩
