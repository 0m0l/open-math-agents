import OMAStatements.S_mo_352937

open OMA.S_mo_352937
open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace OMA.P_mo_352937

/-! ### Part 1: Countable dense enumeration and punctured plane manifold -/

noncomputable def qSeq (n : ℕ) : ℝ :=
  ((Denumerable.eqv ℚ).symm n : ℝ)

lemma qSeq_injective : Function.Injective qSeq := by
  intro m n h
  unfold qSeq at h
  exact (Denumerable.eqv ℚ).symm.injective (Rat.cast_injective h)

def denseSet : Set ℝ := Set.range qSeq

lemma denseSet_countable : denseSet.Countable := Set.countable_range qSeq

lemma denseSet_dense : Dense denseSet := by
  have hrange : denseSet = Set.range ((↑) : ℚ → ℝ) := by
    ext x
    simp only [denseSet, Set.mem_range, qSeq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(Denumerable.eqv ℚ).symm n, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨Denumerable.eqv ℚ r, by simp⟩
  rw [hrange]
  exact Rat.denseRange_cast

def punctureSet : Set (ℝ × ℝ) := {p | ∃ n : ℕ, p = (qSeq n, (n : ℝ))}

lemma isOpen_punctureSet_compl : IsOpen punctureSetᶜ := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  set N : ℕ := Nat.ceil (max 0 (p.2 + 1)) + 1
  set finPts : Set (ℝ × ℝ) := (fun n : ℕ => (qSeq n, (n : ℝ))) '' (Finset.range N : Set ℕ)
  have hfin : finPts.Finite := (Finset.finite_toSet _).image _
  have hopen1 : IsOpen {z : ℝ × ℝ | z.2 < p.2 + 1} :=
    isOpen_lt continuous_snd continuous_const
  have hopen2 : IsOpen finPtsᶜ := hfin.isClosed.isOpen_compl
  have hmem1 : p ∈ {z : ℝ × ℝ | z.2 < p.2 + 1} := by simp
  have hmem2 : p ∈ finPtsᶜ := by
    intro h
    rcases h with ⟨n, _, rfl⟩
    exact hp ⟨n, rfl⟩
  refine Filter.mem_of_superset ((hopen1.inter hopen2).mem_nhds ⟨hmem1, hmem2⟩) ?_
  intro z ⟨hz1, hz2⟩ hC
  rcases hC with ⟨n, rfl⟩
  have hn : n < N := by
    have h1 : (n : ℝ) < p.2 + 1 := hz1
    have h2 : (n : ℝ) ≤ max 0 (p.2 + 1) := le_trans h1.le (le_max_right _ _)
    have h3 : n ≤ Nat.ceil (max 0 (p.2 + 1)) := Nat.le_ceil _ |> fun h => by
      exact_mod_cast le_trans h2 h
    omega
  exact hz2 ⟨n, Finset.mem_range.mpr hn, rfl⟩

def MOpen : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨punctureSetᶜ, isOpen_punctureSet_compl⟩

lemma lower_half_mem_MOpen (x : ℝ) {y : ℝ} (hy : y < 0) : (x, y) ∈ MOpen := by
  rintro ⟨n, h⟩
  have hy' : y = (n : ℝ) := congrArg Prod.snd h
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma not_mem_denseSet_mem_MOpen {x : ℝ} (hx : x ∉ denseSet) (y : ℝ) : (x, y) ∈ MOpen := by
  rintro ⟨n, h⟩
  have hx' : x = qSeq n := congrArg Prod.fst h
  exact hx ⟨n, hx'.symm⟩

lemma exists_not_mem_denseSet_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, x ∉ denseSet := by
  by_contra h
  push_neg at h
  have hsub : Ioo a b ⊆ denseSet := fun x hx => h x hx
  have hcount : (Ioo a b).Countable := denseSet_countable.mono hsub
  have hcard := hcount.le_aleph0
  have hunc : ¬ (Ioo a b).Countable := by
    rw [Set.countable_iff_exists_injective]
    intro ⟨f, hf⟩
    have h1 : Cardinal.mk (Ioo a b) ≤ Cardinal.aleph0 := by
      simpa using Cardinal.mk_le_of_injective hf
    rw [Cardinal.mk_Ioo_real hab] at h1
    exact not_le_of_gt Cardinal.aleph0_lt_continuum h1
  exact hunc hcount

lemma connectedSpace_MOpen : ConnectedSpace MOpen := by
  have hbase : ((0 : ℝ), (-1 : ℝ)) ∈ MOpen := lower_half_mem_MOpen 0 (by norm_num)
  have hpc : IsPathConnected (Set.univ : Set MOpen) := by
    refine ⟨⟨(0, -1), hbase⟩, trivial, ?_⟩
    intro p _
    have hjoin_lower : ∀ (x : ℝ), JoinedIn (Set.univ : Set MOpen)
        ⟨(0, -1), hbase⟩ ⟨(x, -1), lower_half_mem_MOpen x (by norm_num)⟩ := by
      intro x
      refine ⟨{
        toFun := fun t => ⟨((t : ℝ) * x, -1), lower_half_mem_MOpen _ (by norm_num)⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact Continuous.prodMk (continuous_subtype_val.mul continuous_const) continuous_const
        source' := by ext <;> simp
        target' := by ext <;> simp
      }, fun _ => trivial⟩
    have hjoin_vert : ∀ (x : ℝ) (hx : x ∉ denseSet) (y : ℝ),
        JoinedIn (Set.univ : Set MOpen)
          ⟨(x, -1), lower_half_mem_MOpen x (by norm_num)⟩
          ⟨(x, y), not_mem_denseSet_mem_MOpen hx y⟩ := by
      intro x hx y
      refine ⟨{
        toFun := fun t => ⟨(x, (1 - (t : ℝ)) * (-1) + (t : ℝ) * y),
          not_mem_denseSet_mem_MOpen hx _⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          refine Continuous.prodMk continuous_const ?_
          fun_prop
        source' := by ext <;> simp
        target' := by ext <;> simp
      }, fun _ => trivial⟩
    rcases p with ⟨⟨x, y⟩, hp⟩
    have hnhds : MOpen.carrier ∈ 𝓝 (x, y) := MOpen.isOpen.mem_nhds hp
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    rcases exists_not_mem_denseSet_in_Ioo (show x < x + ε / 2 by linarith) with ⟨x', hx', hx'D⟩
    have hseg : ∀ t : unitInterval, ((1 - (t : ℝ)) * x + (t : ℝ) * x', y) ∈ MOpen := by
      intro t
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simp [hε]⟩
      rw [Real.dist_eq]
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hdiff : (1 - (t : ℝ)) * x + (t : ℝ) * x' - x = (t : ℝ) * (x' - x) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg ht0, abs_of_pos (sub_pos.mpr hx'.1)]
      have hle : (t : ℝ) * (x' - x) ≤ 1 * (x' - x) :=
        mul_le_mul_of_nonneg_right ht1 (sub_pos.mpr hx'.1).le
      linarith [hx'.2]
    have hjoin_horiz : JoinedIn (Set.univ : Set MOpen)
        ⟨(x, y), hp⟩ ⟨(x', y), not_mem_denseSet_mem_MOpen hx'D y⟩ := by
      refine ⟨{
        toFun := fun t => ⟨((1 - (t : ℝ)) * x + (t : ℝ) * x', y), hseg t⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          refine Continuous.prodMk ?_ continuous_const
          fun_prop
        source' := by ext <;> simp
        target' := by ext <;> simp
      }, fun _ => trivial⟩
    exact ((hjoin_lower x').trans (hjoin_vert x' hx'D y)).trans hjoin_horiz.symm
  exact { isPreconnected_univ := hpc.isConnected.isPreconnected, toNonempty := ⟨⟨(0, -1), hbase⟩⟩ }

/-! ### Part 2: No global translating flow exists -/

def projF (p : MOpen) : ℝ := p.1.1

lemma no_global_flow :
    ¬ ∃ Fl : ℝ × MOpen → MOpen,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ Fl ∧
        (∀ x, Fl (0, x) = x) ∧
        (∀ (s t : ℝ) (x : MOpen), Fl (s, Fl (t, x)) = Fl (s + t, x)) ∧
        (∀ (t : ℝ) (x : MOpen), projF (Fl (t, x)) = projF x + t) := by
  rintro ⟨Fl, hFl_diff, hFl0, hFl_add, hFl_f⟩
  have hFl_cont : Continuous Fl := hFl_diff.continuous
  rcases exists_not_mem_denseSet_in_Ioo (show (0 : ℝ) < 1 by norm_num) with ⟨z, _, hzD⟩
  set q0 : ℝ := qSeq 0
  set g : ℝ → ℝ := fun y => (Fl (q0 - z, ⟨(z, y), not_mem_denseSet_mem_MOpen hzD y⟩)).1.2
  have hg_cont : Continuous g := by
    refine continuous_snd.comp (continuous_subtype_val.comp (hFl_cont.comp ?_))
    refine Continuous.prodMk continuous_const (Continuous.subtype_mk ?_ _)
    exact Continuous.prodMk continuous_const continuous_id
  have hg_ne0 : ∀ y : ℝ, g y ≠ 0 := by
    intro y hy
    set w := Fl (q0 - z, ⟨(z, y), not_mem_denseSet_mem_MOpen hzD y⟩)
    have hw1 : w.1.1 = q0 := by
      have := hFl_f (q0 - z) ⟨(z, y), not_mem_denseSet_mem_MOpen hzD y⟩
      simp only [projF] at this
      linarith
    have hw2 : w.1.2 = 0 := hy
    have hwC : w.1 ∈ punctureSet := ⟨0, Prod.ext hw1 (by simpa using hw2)⟩
    exact w.2 hwC
  have hg_hit : ∀ y0 : ℝ, (q0, y0) ∈ MOpen → ∃ y : ℝ, g y = y0 := by
    intro y0 hy0
    set p0 : MOpen := ⟨(q0, y0), hy0⟩
    set w := Fl (z - q0, p0)
    have hw1 : w.1.1 = z := by
      have := hFl_f (z - q0) p0
      simp only [projF] at this
      linarith
    refine ⟨w.1.2, ?_⟩
    have hw_eq : (⟨(z, w.1.2), not_mem_denseSet_mem_MOpen hzD w.1.2⟩ : MOpen) = w := by
      apply Subtype.ext
      exact Prod.ext hw1.symm rfl
    show (Fl (q0 - z, ⟨(z, w.1.2), not_mem_denseSet_mem_MOpen hzD w.1.2⟩)).1.2 = y0
    rw [hw_eq, hFl_add]
    have h0 : q0 - z + (z - q0) = 0 := by ring
    rw [h0, hFl0]
  have hneg_mem : (q0, (-1 : ℝ)) ∈ MOpen := lower_half_mem_MOpen q0 (by norm_num)
  have hpos_mem : (q0, (1 : ℝ)) ∈ MOpen := by
    rintro ⟨n, h⟩
    have h1 : q0 = qSeq n := congrArg Prod.fst h
    have h2 : (1 : ℝ) = (n : ℝ) := congrArg Prod.snd h
    have hn : 0 = n := qSeq_injective h1
    subst hn
    norm_num at h2
  rcases hg_hit (-1) hneg_mem with ⟨y1, hy1⟩
  rcases hg_hit 1 hpos_mem with ⟨y2, hy2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g y1) (g y2) := by
    rw [hy1, hy2]; constructor <;> norm_num
  have hrange := intermediate_value_univ y1 y2 hg_cont h0_mem
  rcases hrange with ⟨y, hy⟩
  exact hg_ne0 y hy

/-! ### Part 3: Inverse Function Theorem helper for smooth bijections on open sets -/

lemma contDiffOn_inv_of_fderiv_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set E} {T : Set F} (hS : IsOpen S) (hT : IsOpen T)
    {f : E → F} {g : F → E}
    (hf : ContDiffOn ℝ ∞ f S)
    (hmaps_g : MapsTo g T S)
    (hleft : ∀ x ∈ S, g (f x) = x)
    (hright : ∀ y ∈ T, f (g y) = y)
    (hderiv : ∀ x ∈ S, ∃ e : E ≃L[ℝ] F, HasFDerivAt f (e : E →L[ℝ] F) x) :
    ContDiffOn ℝ ∞ g T := by
  intro y hy
  have hxS : g y ∈ S := hmaps_g hy
  have hfy : f (g y) = y := hright y hy
  have hfat : ContDiffAt ℝ ∞ f (g y) := hf.contDiffAt (hS.mem_nhds hxS)
  rcases hderiv (g y) hxS with ⟨e, he⟩
  have hloc_diff : ContDiffAt ℝ ∞ (hfat.localInverse he (by simp)) (f (g y)) :=
    hfat.to_localInverse he (by simp)
  rw [hfy] at hloc_diff
  have hloc_val : hfat.localInverse he (by simp) y = g y := by
    simpa [hfy] using hfat.localInverse_apply_image he (by simp)
  have hloc_mem : ∀ᶠ z in 𝓝 y, hfat.localInverse he (by simp) z ∈ S := by
    have hcont : ContinuousAt (hfat.localInverse he (by simp)) y := hloc_diff.continuousAt
    exact hcont.eventually (hS.mem_nhds (by rw [hloc_val]; exact hxS))
  have hloc_right : ∀ᶠ z in 𝓝 y, f (hfat.localInverse he (by simp) z) = z := by
    have h := (hfat.hasStrictFDerivAt' he (by simp)).eventually_right_inverse
    rw [hfy] at h
    exact h
  have heq : g =ᶠ[𝓝 y] hfat.localInverse he (by simp) := by
    filter_upwards [hloc_mem, hloc_right] with z hzS hfz
    calc g z = g (f (hfat.localInverse he (by simp) z)) := by rw [hfz]
      _ = hfat.localInverse he (by simp) z := hleft _ hzS
  exact (hloc_diff.congr_of_eventuallyEq heq).contDiffWithinAt

/-! ### Part 4: Back-and-forth C^∞ diffeomorphism of ℝ mapping A onto B -/

noncomputable def bump0 : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

lemma bump0_contDiff : ContDiff ℝ ∞ (bump0 : ℝ → ℝ) := bump0.contDiff

lemma nat_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma bump0_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : bump0 x = 1 :=
  bump0.one_of_mem_closedBall (by simpa [bump0, Metric.mem_closedBall, Real.dist_eq] using hx)

lemma bump0_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : bump0 x = 0 :=
  bump0.zero_of_le_dist (by simpa [bump0, Real.dist_eq] using hx)

lemma bump0_deriv_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv (bump0 : ℝ → ℝ) t| ≤ M := by
  have hsupp : HasCompactSupport (deriv (bump0 : ℝ → ℝ)) := bump0.hasCompactSupport.deriv
  have hcont : Continuous (deriv (bump0 : ℝ → ℝ)) :=
    (bump0_contDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).continuous_deriv (by simp)
  rcases hcont.bounded_above_of_compact_support hsupp with ⟨C, hC⟩
  refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
  exact le_trans (by simpa [Real.norm_eq_abs] using hC t) (le_max_right _ _)

lemma lower_deriv_linear_growth {φ : ℝ → ℝ} (hdiff : Differentiable ℝ φ)
    (hderiv : ∀ x, (1 / 2 : ℝ) ≤ deriv φ x) :
    (∀ x y, x ≤ y → (1 / 2 : ℝ) * (y - x) ≤ φ y - φ x) ∧
    StrictMono φ ∧ Function.Surjective φ := by
  have hgrowth : ∀ x y, x ≤ y → (1 / 2 : ℝ) * (y - x) ≤ φ y - φ x := by
    intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · rcases exists_deriv_eq_slope φ hlt hdiff.continuous.continuousOn
        (fun z _ => hdiff.differentiableAt.differentiableWithinAt) with ⟨c, _, hc⟩
      have hpos : 0 < y - x := sub_pos.mpr hlt
      have hc' : (1 / 2 : ℝ) ≤ (φ y - φ x) / (y - x) := hc ▸ hderiv c
      exact (le_div_iff₀ hpos).mp hc'
  have hstrict : StrictMono φ := by
    intro x y hlt
    have := hgrowth x y hlt.le
    linarith
  have hsurj : Function.Surjective φ := by
    intro w
    have hhi : w ≤ φ (max 0 (2 * (w - φ 0))) := by
      have h0 : (0 : ℝ) ≤ max 0 (2 * (w - φ 0)) := le_max_left _ _
      have hg := hgrowth 0 _ h0
      have h1 : 2 * (w - φ 0) ≤ max 0 (2 * (w - φ 0)) := le_max_right _ _
      linarith
    have hlo : φ (min 0 (2 * (w - φ 0))) ≤ w := by
      have h0 : min 0 (2 * (w - φ 0)) ≤ 0 := min_le_left _ _
      have hg := hgrowth _ 0 h0
      have h1 : min 0 (2 * (w - φ 0)) ≤ 2 * (w - φ 0) := min_le_right _ _
      linarith
    exact intermediate_value_univ _ _ hdiff.continuous ⟨hlo, hhi⟩
  exact ⟨hgrowth, hstrict, hsurj⟩

lemma hasCompactSupport_bump_comp {φ : ℝ → ℝ} (hdiff : Differentiable ℝ φ)
    (hderiv : ∀ x, (1 / 2 : ℝ) ≤ deriv φ x) (z : ℝ) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (fun x => bump0 ((φ x - z) / r)) := by
  have hgrowth := (lower_deriv_linear_growth hdiff hderiv).1
  set R : ℝ := 2 * (|z - φ 0| + r) + 1
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  have hlt : |(φ x - z) / r| < 1 := by
    by_contra hge
    push_neg at hge
    exact hx (bump0_zero_of_one_le_abs hge)
  rw [abs_div, abs_of_pos hr, div_lt_one hr] at hlt
  have hdiff0 : |φ x - φ 0| ≤ |z - φ 0| + r := by
    have h1 : φ x - φ 0 = (φ x - z) + (z - φ 0) := by ring
    rw [h1]
    exact le_trans (abs_add_le _ _) (by linarith)
  constructor
  · by_contra hle
    push_neg at hle
    have hx0 : x ≤ 0 := by
      have : 0 ≤ |z - φ 0| + r := by positivity
      linarith
    have hg := hgrowth x 0 hx0
    have hneg : φ 0 - φ x ≤ |φ x - φ 0| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  · by_contra hge
    push_neg at hge
    have hx0 : 0 ≤ x := by
      have : 0 ≤ |z - φ 0| + r := by positivity
      linarith
    have hg := hgrowth 0 x hx0
    have hpos : φ x - φ 0 ≤ |φ x - φ 0| := le_abs_self _
    linarith

lemma exists_bound_iteratedDeriv_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ n, ∀ x : ℝ, |iteratedDeriv j g x| ≤ M := by
  have hbound : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv j g x| ≤ M := by
    intro j
    have hsupp_j : HasCompactSupport (iteratedDeriv j g) := by
      induction j with
      | zero => simpa [iteratedDeriv_zero] using hsupp
      | succ k ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
    have hcont_j : Continuous (iteratedDeriv j g) :=
      hg.continuous_iteratedDeriv j (nat_le_infty j)
    rcases hcont_j.bounded_above_of_compact_support hsupp_j with ⟨C, hC⟩
    exact ⟨max 0 C, le_max_left _ _, fun x =>
      le_trans (by simpa [Real.norm_eq_abs] using hC x) (le_max_right _ _)⟩
  choose fM hfM0 hfM using hbound
  refine ⟨max 1 ((Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ fM),
    le_max_left _ _, ?_⟩
  intro j hj x
  have hj' : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact le_trans (hfM j x)
    (le_trans (Finset.le_sup' fM hj') (le_max_right _ _))

lemma exists_radius_disjoint_finset (G : Finset ℝ) {z : ℝ} (hz : z ∉ G) :
    ∃ r : ℝ, 0 < r ∧ ∀ g ∈ G, r ≤ |g - z| := by
  by_cases hG : G.Nonempty
  · refine ⟨G.inf' hG (fun g => |g - z|), ?_, fun g hg => Finset.inf'_le _ hg⟩
    rw [Finset.lt_inf'_iff]
    intro g hg
    exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hz (h ▸ hg)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hG
    subst hG
    exact ⟨1, by norm_num, by simp⟩

lemma exists_bump_perturbation {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ x, (1 / 2 : ℝ) ≤ deriv φ x)
    (G : Finset ℝ) {z : ℝ} (hz : z ∉ G) (n : ℕ) :
    ∃ (r δ : ℝ), 0 < r ∧ 0 < δ ∧ δ ≤ r / 2 ∧ (∀ g ∈ G, r ≤ |g - z|) ∧
      ∀ c : ℝ, |c| < δ →
        let ψ : ℝ → ℝ := fun t => t + c * bump0 ((t - z) / r)
        ContDiff ℝ ∞ (ψ ∘ φ) ∧
        (∀ g ∈ G, ψ g = g) ∧
        (∀ t : ℝ, 1 - (1 / 2 : ℝ) ^ (n + 3) ≤ deriv ψ t) ∧
        (∀ j ≤ n, ∀ x : ℝ, |iteratedDeriv j (fun x => ψ (φ x) - φ x) x| ≤ (1 / 2 : ℝ) ^ n) := by
  rcases exists_radius_disjoint_finset G hz with ⟨r, hr, hGr⟩
  have hg_diff : ContDiff ℝ ∞ (fun x => bump0 ((φ x - z) / r)) := by
    refine bump0_contDiff.comp ?_
    exact (hφ.sub contDiff_const).div_const r
  have hg_supp : HasCompactSupport (fun x => bump0 ((φ x - z) / r)) :=
    hasCompactSupport_bump_comp (hφ.differentiable (by simp)) hφ' z hr
  rcases exists_bound_iteratedDeriv_le hg_diff hg_supp n with ⟨M, hM1, hM⟩
  rcases bump0_deriv_bounded with ⟨Mb, hMb0, hMb⟩
  set δ : ℝ := min (r / 2) (min ((1 / 2 : ℝ) ^ n / M) (r * (1 / 2 : ℝ) ^ (n + 3) / (Mb + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · exact div_pos (by positivity) (by linarith)
    · exact div_pos (by positivity) (by linarith)
  refine ⟨r, δ, hr, hδ_pos, min_le_left _ _, hGr, ?_⟩
  intro c hc
  set ψ : ℝ → ℝ := fun t => t + c * bump0 ((t - z) / r)
  have hψ_diff : ContDiff ℝ ∞ ψ := by
    refine contDiff_id.add (contDiff_const.mul (bump0_contDiff.comp ?_))
    exact (contDiff_id.sub contDiff_const).div_const r
  refine ⟨hψ_diff.comp hφ, ?_, ?_, ?_⟩
  · intro g hg
    have hge : 1 ≤ |(g - z) / r| := by
      rw [abs_div, abs_of_pos hr, one_le_div hr]
      exact hGr g hg
    simp [ψ, bump0_zero_of_one_le_abs hge]
  · intro t
    have hdt : HasDerivAt (fun s : ℝ => (s - z) / r) (1 / r) t := by
      simpa using ((hasDerivAt_id t).sub_const z).div_const r
    have hdb : HasDerivAt (fun s : ℝ => bump0 ((s - z) / r))
        (deriv (bump0 : ℝ → ℝ) ((t - z) / r) * (1 / r)) t :=
      ((bump0_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).comp t hdt
    have hdψ : HasDerivAt ψ (1 + c * (deriv (bump0 : ℝ → ℝ) ((t - z) / r) * (1 / r))) t :=
      (hasDerivAt_id t).add (hdb.const_mul c)
    rw [hdψ.deriv]
    have hc2 : |c| ≤ r * (1 / 2 : ℝ) ^ (n + 3) / (Mb + 1) :=
      le_trans hc.le (le_trans (min_le_right _ _) (min_le_right _ _))
    have hterm : |c * (deriv (bump0 : ℝ → ℝ) ((t - z) / r) * (1 / r))| ≤ (1 / 2 : ℝ) ^ (n + 3) := by
      rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos hr]
      have h1 : |c| * (|deriv (bump0 : ℝ → ℝ) ((t - z) / r)| * (1 / r)) ≤
          (r * (1 / 2 : ℝ) ^ (n + 3) / (Mb + 1)) * (Mb * (1 / r)) := by
        gcongr
        exact hMb _
      have h2 : (r * (1 / 2 : ℝ) ^ (n + 3) / (Mb + 1)) * (Mb * (1 / r)) =
          (1 / 2 : ℝ) ^ (n + 3) * (Mb / (Mb + 1)) := by
        field_simp [hr.ne', (show (Mb + 1 : ℝ) ≠ 0 by linarith)]
      have h3 : Mb / (Mb + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      calc |c| * (|deriv (bump0 : ℝ → ℝ) ((t - z) / r)| * (1 / r))
          ≤ (1 / 2 : ℝ) ^ (n + 3) * (Mb / (Mb + 1)) := h2 ▸ h1
        _ ≤ (1 / 2 : ℝ) ^ (n + 3) * 1 := by gcongr
        _ = (1 / 2 : ℝ) ^ (n + 3) := mul_one _
    linarith [neg_abs_le (c * (deriv (bump0 : ℝ → ℝ) ((t - z) / r) * (1 / r)))]
  · intro j hj x
    have hfun : (fun x => ψ (φ x) - φ x) = (fun x => c * bump0 ((φ x - z) / r)) := by
      ext y; simp [ψ]
    rw [hfun, iteratedDeriv_const_mul_field, abs_mul]
    have hc1 : |c| ≤ (1 / 2 : ℝ) ^ n / M :=
      le_trans hc.le (le_trans (min_le_right _ _) (min_le_left _ _))
    calc |c| * |iteratedDeriv j (fun x => bump0 ((φ x - z) / r)) x|
        ≤ ((1 / 2 : ℝ) ^ n / M) * M := by gcongr; exact hM j hj x
      _ = (1 / 2 : ℝ) ^ n := div_mul_cancel₀ _ (by linarith)

lemma deriv_step_lower_bound (n : ℕ) {a b : ℝ}
    (ha : 1 / 2 + (1 / 2 : ℝ) ^ (n + 1) ≤ a)
    (hb : 1 - (1 / 2 : ℝ) ^ (n + 3) ≤ b) :
    1 / 2 + (1 / 2 : ℝ) ^ (n + 2) ≤ b * a := by
  have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 3) := by
    have : (1 / 2 : ℝ) ^ (n + 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h2 : 0 ≤ 1 / 2 + (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hmul : (1 - (1 / 2 : ℝ) ^ (n + 3)) * (1 / 2 + (1 / 2 : ℝ) ^ (n + 1)) ≤ b * a :=
    mul_le_mul hb ha h2 (le_trans h1 hb)
  have hp1 : (1 / 2 : ℝ) ^ (n + 1) = 4 * (1 / 2 : ℝ) ^ (n + 3) := by ring
  have hp2 : (1 / 2 : ℝ) ^ (n + 2) = 2 * (1 / 2 : ℝ) ^ (n + 3) := by ring
  have hpow : (1 / 2 : ℝ) ^ (n + 3) * (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 3) := by
    have : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n + 3)]
  have hexp : 1 / 2 + (1 / 2 : ℝ) ^ (n + 2) ≤
      (1 - (1 / 2 : ℝ) ^ (n + 3)) * (1 / 2 + (1 / 2 : ℝ) ^ (n + 1)) := by
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n + 3)]
  exact le_trans hexp hmul

structure BFState (A B : Set ℝ) (n : ℕ) where
  φ : ℝ → ℝ
  F : Finset ℝ
  hdiff : ContDiff ℝ ∞ φ
  hderiv : ∀ x, 1 / 2 + (1 / 2 : ℝ) ^ (n + 1) ≤ deriv φ x
  hFA : ∀ x ∈ F, x ∈ A
  hFB : ∀ x ∈ F, φ x ∈ B

noncomputable def bfStep {A B : Set ℝ} (hA_dense : Dense A) (hB_dense : Dense B)
    (a b : ℕ → ℝ) (ha : ∀ k, a k ∈ A) (hb : ∀ k, b k ∈ B)
    (n : ℕ) (st : BFState A B n) :
    { st' : BFState A B (n + 1) //
      st.F ⊆ st'.F ∧
      (∀ x ∈ st.F, st'.φ x = st.φ x) ∧
      (∀ j ≤ n, ∀ x : ℝ, |iteratedDeriv j (fun x => st'.φ x - st.φ x) x| ≤ (1 / 2 : ℝ) ^ n) ∧
      (n % 2 = 0 → a (n / 2) ∈ st'.F) ∧
      (n % 2 = 1 → ∃ x ∈ st'.F, st'.φ x = b (n / 2)) } := by
  have hφ_half : ∀ x, (1 / 2 : ℝ) ≤ deriv st.φ x := fun x => by
    have := st.hderiv x
    linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n + 1)]
  have hφ_props := lower_deriv_linear_growth (st.hdiff.differentiable (by simp)) hφ_half
  have h_noop : ∃ st' : BFState A B (n + 1),
      st'.φ = st.φ ∧ st'.F = st.F := by
    refine ⟨⟨st.φ, st.F, st.hdiff, fun x => ?_, st.hFA, st.hFB⟩, rfl, rfl⟩
    have := st.hderiv x
    have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      have : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by ring
      linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n + 1)]
    linarith
  by_cases hpar : n % 2 = 0
  · set ak := a (n / 2)
    by_cases hak : ak ∈ st.F
    · refine ⟨⟨st.φ, st.F, st.hdiff, fun x => ?_, st.hFA, st.hFB⟩,
        Subset.rfl, fun _ _ => rfl, ?_, fun _ => hak, fun h => by omega⟩
      · have := st.hderiv x
        have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
          have : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by ring
          linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n + 1)]
        linarith
      · intro j _ x
        have hzero : (fun y => st.φ y - st.φ y) = (0 : ℝ → ℝ) := by ext; simp
        rw [hzero, iteratedDeriv_const_zero]
        simp [pow_nonneg]
    · set G : Finset ℝ := st.F.image st.φ
      set z : ℝ := st.φ ak
      have hz : z ∉ G := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hxF, hxeq⟩
        exact hak (hφ_props.2.1.injective hxeq ▸ hxF)
      have hstep := exists_bump_perturbation st.hdiff hφ_half G hz n
      let r := hstep.choose
      let δ := hstep.choose_spec.choose
      have hspec := hstep.choose_spec.choose_spec
      have hr : 0 < r := hspec.1
      have hδ : 0 < δ := hspec.2.1
      have hpert := hspec.2.2.2.2
      have hball_nonempty : (Metric.ball z δ ∩ B).Nonempty :=
        hB_dense.inter_open_nonempty (Metric.ball z δ) Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
      let b0 := hball_nonempty.choose
      have hb0_ball : b0 ∈ Metric.ball z δ := hball_nonempty.choose_spec.1
      have hb0_B : b0 ∈ B := hball_nonempty.choose_spec.2
      have hc_lt : |b0 - z| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hb0_ball
      have hres := hpert (b0 - z) hc_lt
      set ψ : ℝ → ℝ := fun t => t + (b0 - z) * bump0 ((t - z) / r)
      have hψ_diff : ContDiff ℝ ∞ ψ := by
        refine contDiff_id.add (contDiff_const.mul (bump0_contDiff.comp ?_))
        exact (contDiff_id.sub contDiff_const).div_const r
      have hderiv' : ∀ x, 1 / 2 + (1 / 2 : ℝ) ^ (n + 2) ≤ deriv (ψ ∘ st.φ) x := by
        intro x
        rw [deriv_comp x (hψ_diff.differentiable (by simp)).differentiableAt
          (st.hdiff.differentiable (by simp)).differentiableAt]
        exact deriv_step_lower_bound n (st.hderiv x) (hres.2.2.1 (st.φ x))
      have hfixF : ∀ x ∈ st.F, ψ (st.φ x) = st.φ x :=
        fun x hx => hres.2.1 (st.φ x) (Finset.mem_image_of_mem st.φ hx)
      have hmap_ak : ψ (st.φ ak) = b0 := by
        simp [ψ, z, bump0_one_of_abs_le (show |(0 : ℝ)| ≤ 1 / 2 by norm_num)]
      refine ⟨⟨ψ ∘ st.φ, insert ak st.F, hres.1, hderiv', ?_, ?_⟩,
        Finset.subset_insert _ _, hfixF, hres.2.2.2,
        fun _ => Finset.mem_insert_self _ _, fun h => by omega⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact ha (n / 2)
        · exact st.hFA x hxF
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · simpa [Function.comp, hmap_ak] using hb0_B
        · simpa [Function.comp, hfixF x hxF] using st.hFB x hxF
  · have hpar1 : n % 2 = 1 := by omega
    set bk := b (n / 2)
    set G : Finset ℝ := st.F.image st.φ
    by_cases hbk : bk ∈ G
    · have hex := Finset.mem_image.mp hbk
      refine ⟨⟨st.φ, st.F, st.hdiff, fun x => ?_, st.hFA, st.hFB⟩,
        Subset.rfl, fun _ _ => rfl, ?_, fun h => by omega,
        fun _ => ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩⟩
      · have := st.hderiv x
        have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
          have : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by ring
          linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n + 1)]
        linarith
      · intro j _ x
        have hzero : (fun y => st.φ y - st.φ y) = (0 : ℝ → ℝ) := by ext; simp
        rw [hzero, iteratedDeriv_const_zero]
        simp [pow_nonneg]
    · have hstep := exists_bump_perturbation st.hdiff hφ_half G hbk n
      let r := hstep.choose
      let δ := hstep.choose_spec.choose
      have hspec := hstep.choose_spec.choose_spec
      have hr : 0 < r := hspec.1
      have hδ : 0 < δ := hspec.2.1
      have hδr : δ ≤ r / 2 := hspec.2.2.1
      have hpert := hspec.2.2.2.2
      have hφA_dense : Dense (st.φ '' A) := by
        rw [dense_iff_inter_open]
        intro U hU ⟨y, hyU⟩
        rcases hφ_props.2.2 y with ⟨x, rfl⟩
        rcases hA_dense.inter_open_nonempty _ (hU.preimage st.hdiff.continuous) ⟨x, hyU⟩ with
          ⟨x', hx'U, hx'A⟩
        exact ⟨st.φ x', hx'U, ⟨x', hx'A, rfl⟩⟩
      have hball_nonempty : (Metric.ball bk δ ∩ (st.φ '' A)).Nonempty :=
        hφA_dense.inter_open_nonempty (Metric.ball bk δ) Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
      let y0 := hball_nonempty.choose
      have hy0_ball : y0 ∈ Metric.ball bk δ := hball_nonempty.choose_spec.1
      have hy0_img : y0 ∈ st.φ '' A := hball_nonempty.choose_spec.2
      let a0 := hy0_img.choose
      have ha0_A : a0 ∈ A := hy0_img.choose_spec.1
      have ha0_eq : st.φ a0 = y0 := hy0_img.choose_spec.2
      have hc_lt : |bk - y0| < δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy0_ball
        exact hy0_ball
      have hres := hpert (bk - y0) hc_lt
      let ψ : ℝ → ℝ := fun t => t + (bk - y0) * bump0 ((t - bk) / r)
      have hψ_diff : ContDiff ℝ ∞ ψ := by
        refine contDiff_id.add (contDiff_const.mul (bump0_contDiff.comp ?_))
        exact (contDiff_id.sub contDiff_const).div_const r
      have hderiv' : ∀ x, 1 / 2 + (1 / 2 : ℝ) ^ (n + 2) ≤ deriv (ψ ∘ st.φ) x := by
        intro x
        rw [deriv_comp x (hψ_diff.differentiable (by simp)).differentiableAt
          (st.hdiff.differentiable (by simp)).differentiableAt]
        exact deriv_step_lower_bound n (st.hderiv x) (hres.2.2.1 (st.φ x))
      have hfixF : ∀ x ∈ st.F, ψ (st.φ x) = st.φ x :=
        fun x hx => hres.2.1 (st.φ x) (Finset.mem_image_of_mem st.φ hx)
      have hmap_a0 : ψ (st.φ a0) = bk := by
        rw [ha0_eq]
        have hle : |(y0 - bk) / r| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_sub_comm]
          linarith
        simp [ψ, bump0_one_of_abs_le hle]
      refine ⟨⟨ψ ∘ st.φ, insert a0 st.F, hres.1, hderiv', ?_, ?_⟩,
        Finset.subset_insert _ _, hfixF, hres.2.2.2,
        fun h => by omega, fun _ => ⟨a0, Finset.mem_insert_self _ _, hmap_a0⟩⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact ha0_A
        · exact st.hFA x hxF
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · simpa [Function.comp, hmap_a0] using hb (n / 2)
        · simpa [Function.comp, hfixF x hxF] using st.hFB x hxF

lemma uniform_cauchy_of_geom_step {f : ℕ → ℝ → ℝ} {N : ℕ}
    (hstep : ∀ n ≥ N, ∀ x : ℝ, |f (n + 1) x - f n x| ≤ (1 / 2 : ℝ) ^ n) :
    ∃ g : ℝ → ℝ, TendstoUniformly f g atTop := by
  have hdiff : ∀ m n, N ≤ m → m ≤ n → ∀ x : ℝ, |f n x - f m x| ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m n hm hmn x
    have hsum : ∀ k : ℕ, |f (m + k) x - f m x| ≤ 2 * (1 / 2 : ℝ) ^ m - 2 * (1 / 2 : ℝ) ^ (m + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have htri : |f (m + (k + 1)) x - f m x| ≤
            |f (m + k + 1) x - f (m + k) x| + |f (m + k) x - f m x| := by
          have : f (m + (k + 1)) x - f m x =
              (f (m + k + 1) x - f (m + k) x) + (f (m + k) x - f m x) := by ring
          rw [this]
          exact abs_add_le _ _
        have hs := hstep (m + k) (by omega) x
        have hpow : (1 / 2 : ℝ) ^ (m + k) = 2 * (1 / 2 : ℝ) ^ (m + (k + 1)) := by ring
        linarith
    have hk := hsum (n - m)
    rw [Nat.add_sub_of_le hmn] at hk
    linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
  have hpoint : ∀ x : ℝ, ∃ y : ℝ, Tendsto (fun n => f n x) atTop (𝓝 y) := by
    intro x
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases exists_pow_lt_of_lt_one (show 0 < ε / 4 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num) with ⟨K, hK⟩
    refine ⟨max N K, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hm' : N ≤ m := le_trans (le_max_left _ _) hm
    have hn' : N ≤ n := le_trans (le_max_left _ _) hn
    have hpow_le : ∀ k, max N K ≤ k → (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K := fun k hk =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hk)
    rcases le_total m n with hle | hle
    · calc |f m x - f n x| = |f n x - f m x| := abs_sub_comm _ _
        _ ≤ 2 * (1 / 2 : ℝ) ^ m := hdiff m n hm' hle x
        _ ≤ 2 * (1 / 2 : ℝ) ^ K := by linarith [hpow_le m hm]
        _ < ε := by linarith
    · calc |f m x - f n x| ≤ 2 * (1 / 2 : ℝ) ^ n := hdiff n m hn' hle x
        _ ≤ 2 * (1 / 2 : ℝ) ^ K := by linarith [hpow_le n hn]
        _ < ε := by linarith
  choose g hg using hpoint
  refine ⟨g, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  rcases exists_pow_lt_of_lt_one (show 0 < ε / 4 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num) with ⟨K, hK⟩
  refine Filter.eventually_atTop.mpr ⟨max N K, fun m hm x => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hle : |f m x - g x| ≤ 2 * (1 / 2 : ℝ) ^ m := by
    have ht : Tendsto (fun n => |f n x - f m x|) atTop (𝓝 |g x - f m x|) :=
      ((hg x).sub tendsto_const_nhds).abs
    have hbound : ∀ᶠ n in atTop, |f n x - f m x| ≤ 2 * (1 / 2 : ℝ) ^ m :=
      Filter.eventually_atTop.mpr ⟨m, fun n hn => hdiff m n (le_trans (le_max_left _ _) hm) hn x⟩
    rw [abs_sub_comm]
    exact le_of_tendsto ht hbound
  have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hm)
  linarith

lemma contDiff_of_forall_hasDerivAt {D : ℕ → ℝ → ℝ}
    (hcont : ∀ j, Continuous (D j))
    (hderiv : ∀ j x, HasDerivAt (D j) (D (j + 1) x) x) :
    ContDiff ℝ ∞ (D 0) := by
  rw [contDiff_infty]
  intro n
  suffices ∀ j, ContDiff ℝ (n : ℕ∞ω) (D j) from this 0
  induction n with
  | zero =>
    intro j
    simpa [contDiff_zero] using hcont j
  | succ k ih =>
    intro j
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hderiv j x).differentiableAt, fun h => by simp at h, ?_⟩
    have hd : deriv (D j) = D (j + 1) := funext fun x => (hderiv j x).deriv
    rw [hd]
    exact ih (j + 1)

lemma exists_smooth_diffeo_real_mapping_dense {A B : Set ℝ}
    (hA_count : A.Countable) (hB_count : B.Countable)
    (hA_dense : Dense A) (hB_dense : Dense B) :
    ∃ (φ ψ : ℝ → ℝ),
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) ∧
      (∀ x, (1 / 2 : ℝ) ≤ deriv φ x) ∧
      (φ '' A = B) := by
  have hA_ne : A.Nonempty := hA_dense.nonempty
  have hB_ne : B.Nonempty := hB_dense.nonempty
  rcases hA_count.exists_eq_range hA_ne with ⟨a, ha_eq⟩
  rcases hB_count.exists_eq_range hB_ne with ⟨b, hb_eq⟩
  have ha : ∀ k, a k ∈ A := fun k => ha_eq ▸ Set.mem_range_self k
  have hb : ∀ k, b k ∈ B := fun k => hb_eq ▸ Set.mem_range_self k
  let st0 : BFState A B 0 :=
    ⟨id, ∅, contDiff_id, fun x => by norm_num, by simp, by simp⟩
  let seq : ∀ n : ℕ, BFState A B n := Nat.rec st0
    (fun n st => (bfStep hA_dense hB_dense a b ha hb n st).1)
  have hseq_sub : ∀ n, (seq n).F ⊆ (seq (n + 1)).F :=
    fun n => (bfStep hA_dense hB_dense a b ha hb n (seq n)).2.1
  have hseq_fix : ∀ n, ∀ x ∈ (seq n).F, (seq (n + 1)).φ x = (seq n).φ x :=
    fun n => (bfStep hA_dense hB_dense a b ha hb n (seq n)).2.2.1
  have hseq_step : ∀ n, ∀ j ≤ n, ∀ x : ℝ,
      |iteratedDeriv j (fun x => (seq (n + 1)).φ x - (seq n).φ x) x| ≤ (1 / 2 : ℝ) ^ n :=
    fun n => (bfStep hA_dense hB_dense a b ha hb n (seq n)).2.2.2.1
  have hseq_even : ∀ n, n % 2 = 0 → a (n / 2) ∈ (seq (n + 1)).F :=
    fun n => (bfStep hA_dense hB_dense a b ha hb n (seq n)).2.2.2.2.1
  have hseq_odd : ∀ n, n % 2 = 1 → ∃ x ∈ (seq (n + 1)).F, (seq (n + 1)).φ x = b (n / 2) :=
    fun n => (bfStep hA_dense hB_dense a b ha hb n (seq n)).2.2.2.2.2
  have hseq_fix_ge : ∀ m n, m ≤ n → ∀ x ∈ (seq m).F, (seq n).φ x = (seq m).φ x := by
    intro m n hmn x hx
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hmk ih =>
      have hsub : (seq m).F ⊆ (seq k).F := by
        clear ih
        induction k, hmk using Nat.le_induction with
        | base => exact Subset.rfl
        | succ l _ ihl => exact ihl.trans (hseq_sub l)
      rw [hseq_fix k x (hsub hx), ih]
  have hlim_j : ∀ j : ℕ, ∃ D : ℝ → ℝ, TendstoUniformly (fun n => iteratedDeriv j (seq n).φ) D atTop := by
    intro j
    refine uniform_cauchy_of_geom_step (N := j) ?_
    intro n hn x
    have hs := hseq_step n j hn x
    have hsub_eq : iteratedDeriv j (fun y => (seq (n + 1)).φ y - (seq n).φ y) x =
        iteratedDeriv j (seq (n + 1)).φ x - iteratedDeriv j (seq n).φ x := by
      have h1 : ContDiffAt ℝ j (seq (n + 1)).φ x := ((seq (n + 1)).hdiff.of_le (nat_le_infty j)).contDiffAt
      have h2 : ContDiffAt ℝ j (seq n).φ x := ((seq n).hdiff.of_le (nat_le_infty j)).contDiffAt
      exact iteratedDeriv_sub h1 h2
    rwa [hsub_eq] at hs
  choose D hD using hlim_j
  have hD_cont : ∀ j, Continuous (D j) := by
    intro j
    refine (hD j).continuous ?_
    exact (Filter.Eventually.of_forall fun n => (seq n).hdiff.continuous_iteratedDeriv j (nat_le_infty j)).frequently
  have hiter_infty : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → ∀ j : ℕ, ContDiff ℝ ∞ (iteratedDeriv j g) := by
    intro g hg j
    induction j with
    | zero => simpa [iteratedDeriv_zero] using hg
    | succ k ih =>
      rw [iteratedDeriv_succ, contDiff_infty]
      intro m
      have h1 : ContDiff ℝ ((m : ℕ∞ω) + 1) (iteratedDeriv k g) := by
        simpa [Nat.cast_succ] using ih.of_le (nat_le_infty (m + 1))
      exact (contDiff_succ_iff_deriv.mp h1).2.2
  have hD_deriv : ∀ j x, HasDerivAt (D j) (D (j + 1) x) x := by
    intro j x
    refine hasDerivAt_of_tendstoUniformly (hD (j + 1)) ?_ (fun y => (hD j).tendsto_at y) x
    refine Filter.Eventually.of_forall fun n y => ?_
    rw [iteratedDeriv_succ]
    exact ((hiter_infty _ (seq n).hdiff j).differentiable (by simp) y).hasDerivAt
  have hφ_diff : ContDiff ℝ ∞ (D 0) := contDiff_of_forall_hasDerivAt hD_cont hD_deriv
  have hφ_deriv_eq : deriv (D 0) = D 1 := funext fun x => (hD_deriv 0 x).deriv
  have hφ_deriv_ge : ∀ x, (1 / 2 : ℝ) ≤ deriv (D 0) x := by
    intro x
    rw [hφ_deriv_eq]
    have ht : Tendsto (fun n => deriv (seq n).φ x) atTop (𝓝 (D 1 x)) := by
      simpa [iteratedDeriv_one] using (hD 1).tendsto_at x
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
    have := (seq n).hderiv x
    linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n + 1)]
  have hprops := lower_deriv_linear_growth (hφ_diff.differentiable (by simp)) hφ_deriv_ge
  have hbij : Function.Bijective (D 0) := ⟨hprops.2.1.injective, hprops.2.2⟩
  let e := Equiv.ofBijective (D 0) hbij
  let ψ : ℝ → ℝ := e.symm
  have hleft : ∀ x, ψ (D 0 x) = x := fun x => e.symm_apply_apply x
  have hright : ∀ y, D 0 (ψ y) = y := fun y => e.apply_symm_apply y
  have hψ_diff : ContDiff ℝ ∞ ψ := by
    rw [← contDiffOn_univ]
    refine contDiffOn_inv_of_fderiv_equiv isOpen_univ isOpen_univ
      hφ_diff.contDiffOn (mapsTo_univ _ _) (fun x _ => hleft x) (fun y _ => hright y) ?_
    intro x _
    have hne : deriv (D 0) x ≠ 0 := by linarith [hφ_deriv_ge x]
    refine ⟨ContinuousLinearEquiv.equivOfInverse
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (D 0) x))
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (D 0) x)⁻¹)
        (fun y => by simp; field_simp [hne])
        (fun y => by simp; field_simp [hne]), ?_⟩
    exact (hφ_diff.differentiable (by simp) x).hasDerivAt.hasFDerivAt
  have himg : D 0 '' A = B := by
    ext y
    constructor
    · rintro ⟨x, hxA, rfl⟩
      rw [ha_eq] at hxA
      rcases hxA with ⟨k, rfl⟩
      have hmem : a k ∈ (seq (2 * k + 1)).F := by
        simpa [Nat.mul_div_cancel_left k (show 0 < 2 by norm_num)] using
          hseq_even (2 * k) (by omega)
      have hval : D 0 (a k) = (seq (2 * k + 1)).φ (a k) := by
        have ht := (hD 0).tendsto_at (a k)
        simp only [iteratedDeriv_zero] at ht
        have hev : ∀ᶠ n in atTop, (seq n).φ (a k) = (seq (2 * k + 1)).φ (a k) :=
          Filter.eventually_atTop.mpr ⟨2 * k + 1, fun n hn => hseq_fix_ge _ _ hn _ hmem⟩
        exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      rw [hval]
      exact (seq (2 * k + 1)).hFB _ hmem
    · intro hyB
      rw [hb_eq] at hyB
      rcases hyB with ⟨k, rfl⟩
      have hodd := hseq_odd (2 * k + 1) (by omega)
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv] at hodd
      rcases hodd with ⟨x, hxF, hxval⟩
      refine ⟨x, (seq (2 * k + 2)).hFA x hxF, ?_⟩
      have ht := (hD 0).tendsto_at x
      simp only [iteratedDeriv_zero] at ht
      have hev : ∀ᶠ n in atTop, (seq n).φ x = (seq (2 * k + 2)).φ x :=
        Filter.eventually_atTop.mpr ⟨2 * k + 2, fun n hn => hseq_fix_ge _ _ hn _ hxF⟩
      have hval : D 0 x = (seq (2 * k + 2)).φ x :=
        tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      rw [hval, hxval]
  exact ⟨D 0, ψ, hφ_diff, hψ_diff, hleft, hright, hφ_deriv_ge, himg⟩

/-! ### Part 5: Open interval diffeomorphism to ℝ and interval-to-interval φ -/

lemma open_interval_classify {I : Set ℝ} (hI : IsOpenInterval I) :
    I = Set.univ ∨ (∃ a : ℝ, I = Set.Ioi a) ∨ (∃ b : ℝ, I = Set.Iio b) ∨
    (∃ a b : ℝ, a < b ∧ I = Set.Ioo a b) := by
  rcases hI with ⟨hopen, hne, hord⟩
  by_cases hba : BddBelow I <;> by_cases hbb : BddAbove I
  · right; right; right
    set a := sInf I
    set b := sSup I
    have hab : a < b := by
      rcases hne with ⟨x, hx⟩
      rcases Metric.isOpen_iff.mp hopen x hx with ⟨ε, hε, hball⟩
      have h1 : x - ε / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq, show (x - ε / 2) - x = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
      have h2 : x + ε / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq, show (x + ε / 2) - x = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
      have ha : a ≤ x - ε / 2 := csInf_le hba h1
      have hb : x + ε / 2 ≤ b := le_csSup hbb h2
      linarith
    refine ⟨a, b, hab, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Metric.isOpen_iff.mp hopen x hx with ⟨ε, hε, hball⟩
      have h1 : x - ε / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq, show (x - ε / 2) - x = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
      have h2 : x + ε / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq, show (x + ε / 2) - x = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hba h1) (by linarith),
             lt_of_lt_of_le (by linarith) (le_csSup hbb h2)⟩
    · rintro ⟨hax, hxb⟩
      rcases exists_lt_of_csInf_lt hne hax with ⟨u, huI, hux⟩
      rcases exists_lt_of_lt_csSup hne hxb with ⟨v, hvI, hxv⟩
      exact hord.out huI hvI ⟨hux.le, hxv.le⟩
  · right; left
    set a := sInf I
    refine ⟨a, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Metric.isOpen_iff.mp hopen x hx with ⟨ε, hε, hball⟩
      have h1 : x - ε / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq, show (x - ε / 2) - x = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
      exact lt_of_le_of_lt (csInf_le hba h1) (by linarith)
    · intro hax
      rcases exists_lt_of_csInf_lt hne hax with ⟨u, huI, hux⟩
      have hnot : ¬ ∀ v ∈ I, v ≤ x := fun h => hbb ⟨x, h⟩
      push_neg at hnot
      rcases hnot with ⟨v, hvI, hxv⟩
      exact hord.out huI hvI ⟨hux.le, hxv.le⟩
  · right; right; left
    set b := sSup I
    refine ⟨b, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Metric.isOpen_iff.mp hopen x hx with ⟨ε, hε, hball⟩
      have h2 : x + ε / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq, show (x + ε / 2) - x = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
      exact lt_of_lt_of_le (by linarith) (le_csSup hbb h2)
    · intro hxb
      rcases exists_lt_of_lt_csSup hne hxb with ⟨v, hvI, hxv⟩
      have hnot : ¬ ∀ u ∈ I, x ≤ u := fun h => hba ⟨x, h⟩
      push_neg at hnot
      rcases hnot with ⟨u, huI, hux⟩
      exact hord.out huI hvI ⟨hux.le, hxv.le⟩
  · left
    ext x
    simp only [Set.mem_univ, iff_true]
    have hnot1 : ¬ ∀ u ∈ I, x ≤ u := fun h => hba ⟨x, h⟩
    have hnot2 : ¬ ∀ v ∈ I, v ≤ x := fun h => hbb ⟨x, h⟩
    push_neg at hnot1 hnot2
    rcases hnot1 with ⟨u, huI, hux⟩
    rcases hnot2 with ⟨v, hvI, hxv⟩
    exact hord.out huI hvI ⟨hux.le, hxv.le⟩

lemma exists_diffeo_interval_real {I : Set ℝ} (hI : IsOpenInterval I) :
    ∃ (α β : ℝ → ℝ),
      MapsTo α I Set.univ ∧ MapsTo β Set.univ I ∧
      (∀ x ∈ I, β (α x) = x) ∧ (∀ t : ℝ, α (β t) = t) ∧
      ContDiffOn ℝ ∞ α I ∧ ContDiff ℝ ∞ β ∧
      (∀ x ∈ I, deriv α x ≠ 0) := by
  rcases open_interval_classify hI with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact ⟨id, id, mapsTo_univ _ _, mapsTo_univ _ _, fun _ _ => rfl, fun _ => rfl,
      contDiffOn_id, contDiff_id, fun _ _ => by simp⟩
  · refine ⟨fun x => Real.log (x - a), fun t => a + Real.exp t,
      mapsTo_univ _ _, fun t _ => by simp [Real.exp_pos t],
      fun x hx => by simp [Real.exp_log (sub_pos.mpr hx)],
      fun t => by simp, ?_, ?_, ?_⟩
    · intro x hx
      have hpos : x - a ≠ 0 := (sub_pos.mpr hx).ne'
      exact ((contDiffAt_id.sub contDiffAt_const).log hpos).contDiffWithinAt
    · exact contDiff_const.add Real.contDiff_exp
    · intro x hx
      have hpos : x - a ≠ 0 := (sub_pos.mpr hx).ne'
      have hd : HasDerivAt (fun y => Real.log (y - a)) ((x - a)⁻¹ * 1) x := by
        simpa using ((hasDerivAt_id x).sub_const a).log hpos
      rw [hd.deriv]
      simp [hpos]
  · refine ⟨fun x => -Real.log (b - x), fun t => b - Real.exp (-t),
      mapsTo_univ _ _, fun t _ => by simp [Real.exp_pos (-t)],
      fun x hx => by simp [Real.exp_log (sub_pos.mpr hx)],
      fun t => by simp, ?_, ?_, ?_⟩
    · intro x hx
      have hpos : b - x ≠ 0 := (sub_pos.mpr hx).ne'
      exact (((contDiffAt_const.sub contDiffAt_id).log hpos).neg).contDiffWithinAt
    · exact contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
    · intro x hx
      have hpos : b - x ≠ 0 := (sub_pos.mpr hx).ne'
      have h1 : HasDerivAt (fun y => b - y) (0 - 1) x := (hasDerivAt_const x b).sub (hasDerivAt_id x)
      rw [zero_sub] at h1
      have h2 := (h1.log hpos).neg
      change deriv (-fun y => Real.log (b - y)) x ≠ 0
      rw [h2.deriv]
      simp [hpos]
  · refine ⟨fun x => Real.log ((x - a) / (b - x)),
      fun t => (a + b * Real.exp t) / (1 + Real.exp t),
      mapsTo_univ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      have he : 0 < Real.exp t := Real.exp_pos t
      have hd : 0 < 1 + Real.exp t := by linarith
      constructor
      · rw [lt_div_iff₀ hd]; nlinarith
      · rw [div_lt_iff₀ hd]; nlinarith
    · intro x hx
      dsimp only
      have hxa : 0 < x - a := sub_pos.mpr hx.1
      have hbx : 0 < b - x := sub_pos.mpr hx.2
      have hpos : 0 < (x - a) / (b - x) := div_pos hxa hbx
      rw [Real.exp_log hpos]
      have hden : b - x ≠ 0 := hbx.ne'
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      field_simp [hden]
      ring
    · intro t
      dsimp only
      have he : 0 < Real.exp t := Real.exp_pos t
      have hd : 0 < 1 + Real.exp t := by linarith
      have hba : 0 < b - a := sub_pos.mpr hab
      have hnum : (a + b * Real.exp t) / (1 + Real.exp t) - a =
          (b - a) * Real.exp t / (1 + Real.exp t) := by
        field_simp [hd.ne']; ring
      have hden : b - (a + b * Real.exp t) / (1 + Real.exp t) =
          (b - a) / (1 + Real.exp t) := by
        field_simp [hd.ne']; ring
      rw [hnum, hden]
      have hquot : ((b - a) * Real.exp t / (1 + Real.exp t)) / ((b - a) / (1 + Real.exp t)) =
          Real.exp t := by
        field_simp [hd.ne', hba.ne']
      rw [hquot, Real.log_exp]
    · intro x hx
      have hxa : 0 < x - a := sub_pos.mpr hx.1
      have hbx : 0 < b - x := sub_pos.mpr hx.2
      have hpos : (x - a) / (b - x) ≠ 0 := (div_pos hxa hbx).ne'
      refine (((contDiffAt_id.sub contDiffAt_const).div
        (contDiffAt_const.sub contDiffAt_id) hbx.ne').log hpos).contDiffWithinAt
    · refine (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).div
        (contDiff_const.add Real.contDiff_exp) (fun t => by linarith [Real.exp_pos t])
    · intro x hx
      have hxa : 0 < x - a := sub_pos.mpr hx.1
      have hbx : 0 < b - x := sub_pos.mpr hx.2
      have hba : 0 < b - a := sub_pos.mpr hab
      have h1 : HasDerivAt (fun y => (y - a) / (b - y))
          ((1 * (b - x) - (x - a) * (-1)) / (b - x) ^ 2) x := by
        have ha' : HasDerivAt (fun y => y - a) 1 x := by simpa using (hasDerivAt_id x).sub_const a
        have hb' : HasDerivAt (fun y => b - y) (-1) x := by
          have h := (hasDerivAt_const x b).sub (hasDerivAt_id x)
          rwa [zero_sub] at h
        exact ha'.div hb' hbx.ne'
      have h2 := h1.log (div_pos hxa hbx).ne'
      rw [h2.deriv]
      have hnum : 1 * (b - x) - (x - a) * (-1) = b - a := by ring
      rw [hnum]
      positivity

lemma exists_diffeo_intervals_dense {I J : Set ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J) :
    ∃ (φ φ_inv : ℝ → ℝ),
      MapsTo φ I J ∧ MapsTo φ_inv J I ∧
      (∀ x ∈ I, φ_inv (φ x) = x) ∧ (∀ y ∈ J, φ (φ_inv y) = y) ∧
      ContDiffOn ℝ ∞ φ I ∧ ContDiffOn ℝ ∞ φ_inv J ∧
      (∀ x ∈ I, deriv φ x ≠ 0) ∧
      (φ '' (I ∩ denseSet) = J ∩ denseSet) := by
  rcases exists_diffeo_interval_real hI with ⟨α, α_inv, hαm, hαim, hαl, hαr, hαd, hαid, hα'⟩
  rcases exists_diffeo_interval_real hJ with ⟨β, β_inv, hβm, hβim, hβl, hβr, hβd, hβid, hβ'⟩
  set A : Set ℝ := α '' (I ∩ denseSet)
  set B : Set ℝ := β '' (J ∩ denseSet)
  have hA_count : A.Countable := (denseSet_countable.mono inter_subset_right).image α
  have hB_count : B.Countable := (denseSet_countable.mono inter_subset_right).image β
  have hA_dense : Dense A := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    rcases hUne with ⟨t, htU⟩
    have hV_open : IsOpen (I ∩ α ⁻¹' U) := by
      have hcont : ContinuousOn α I := hαd.continuousOn
      exact hcont.isOpen_inter_preimage hI.1 hU
    have hV_ne : (I ∩ α ⁻¹' U).Nonempty :=
      ⟨α_inv t, hαim (mem_univ t), by simpa [hαr t] using htU⟩
    rcases denseSet_dense.inter_open_nonempty _ hV_open hV_ne with ⟨x, ⟨hxI, hxU⟩, hxD⟩
    exact ⟨α x, hxU, ⟨x, ⟨hxI, hxD⟩, rfl⟩⟩
  have hB_dense : Dense B := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    rcases hUne with ⟨t, htU⟩
    have hV_open : IsOpen (J ∩ β ⁻¹' U) := by
      have hcont : ContinuousOn β J := hβd.continuousOn
      exact hcont.isOpen_inter_preimage hJ.1 hU
    have hV_ne : (J ∩ β ⁻¹' U).Nonempty :=
      ⟨β_inv t, hβim (mem_univ t), by simpa [hβr t] using htU⟩
    rcases denseSet_dense.inter_open_nonempty _ hV_open hV_ne with ⟨y, ⟨hyJ, hyU⟩, hyD⟩
    exact ⟨β y, hyU, ⟨y, ⟨hyJ, hyD⟩, rfl⟩⟩
  rcases exists_smooth_diffeo_real_mapping_dense hA_count hB_count hA_dense hB_dense with
    ⟨γ, γ_inv, hγd, hγid, hγl, hγr, hγ', hγAB⟩
  refine ⟨β_inv ∘ γ ∘ α, α_inv ∘ γ_inv ∘ β, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact hβim (mem_univ _)
  · intro y hy; exact hαim (mem_univ _)
  · intro x hx; simp [Function.comp, hβr, hγl, hαl x hx]
  · intro y hy; simp [Function.comp, hαr, hγr, hβl y hy]
  · exact (hβid.comp hγd).contDiffOn.comp hαd (mapsTo_univ _ _)
  · exact (hαid.comp hγid).contDiffOn.comp hβd (mapsTo_univ _ _)
  · intro x hx
    have hdα : HasDerivAt α (deriv α x) x :=
      ((hαd.contDiffAt (hI.1.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
    have hdγ : HasDerivAt γ (deriv γ (α x)) (α x) :=
      (hγd.differentiable (by simp) (α x)).hasDerivAt
    have hdβi : HasDerivAt β_inv (deriv β_inv (γ (α x))) (γ (α x)) :=
      (hβid.differentiable (by simp) (γ (α x))).hasDerivAt
    have hcomp : HasDerivAt (β_inv ∘ γ ∘ α)
        (deriv β_inv (γ (α x)) * (deriv γ (α x) * deriv α x)) x :=
      hdβi.comp x (hdγ.comp x hdα)
    rw [hcomp.deriv]
    have hβi_ne : deriv β_inv (γ (α x)) ≠ 0 := by
      have hmemJ : β_inv (γ (α x)) ∈ J := hβim (mem_univ _)
      have hdβ : HasDerivAt β (deriv β (β_inv (γ (α x)))) (β_inv (γ (α x))) :=
        ((hβd.contDiffAt (hJ.1.mem_nhds hmemJ)).differentiableAt (by simp)).hasDerivAt
      have h1 : HasDerivAt (β ∘ β_inv) (deriv β (β_inv (γ (α x))) * deriv β_inv (γ (α x)))
          (γ (α x)) := hdβ.comp _ hdβi
      have h2 : β ∘ β_inv = id := funext hβr
      rw [h2] at h1
      have hmul : deriv β (β_inv (γ (α x))) * deriv β_inv (γ (α x)) = 1 :=
        h1.unique (hasDerivAt_id _)
      intro h0
      rw [h0, mul_zero] at hmul
      norm_num at hmul
    have hγ_ne : deriv γ (α x) ≠ 0 := by linarith [hγ' (α x)]
    exact mul_ne_zero hβi_ne (mul_ne_zero hγ_ne (hα' x hx))
  · ext y
    constructor
    · rintro ⟨x, ⟨hxI, hxD⟩, rfl⟩
      have h1 : γ (α x) ∈ B := by
        rw [← hγAB]
        exact ⟨α x, ⟨x, ⟨hxI, hxD⟩, rfl⟩, rfl⟩
      rcases h1 with ⟨y', ⟨hy'J, hy'D⟩, hy'eq⟩
      have h2 : β_inv (γ (α x)) = y' := by rw [← hy'eq, hβl y' hy'J]
      rw [Function.comp, Function.comp, h2]
      exact ⟨hy'J, hy'D⟩
    · rintro ⟨hyJ, hyD⟩
      have h1 : β y ∈ B := ⟨y, ⟨hyJ, hyD⟩, rfl⟩
      rw [← hγAB] at h1
      rcases h1 with ⟨t, ⟨x, ⟨hxI, hxD⟩, rfl⟩, hteq⟩
      refine ⟨x, ⟨hxI, hxD⟩, ?_⟩
      simp only [Function.comp, hteq, hβl y hyJ]

/-! ### Part 6: Vertical diffeomorphism g_n moving a_n to b_n inside (m_n + 1/8, M_n - 1/8) -/

lemma exists_vertical_bump_diffeo (a b : ℝ) :
    let m := min a b - 1 / 2
    let M := max a b + 1 / 2
    ∃ g : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧
      (∀ y, 0 < deriv g y) ∧
      (∀ y, y ≤ m + 1 / 8 → g y = y) ∧
      (∀ y, M - 1 / 8 ≤ y → g y = y) ∧
      g a = b := by
  intro m M
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hm : m = a - 1 / 2 := by simp [m, min_eq_left hab.le]
    have hM : M = b + 1 / 2 := by simp [M, max_eq_right hab.le]
    let b1 : ContDiffBump (a - 3 / 16) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
    let b2 : ContDiffBump ((a + b + 3 / 8) / 2) :=
      ⟨(b - a + 1 / 8) / 2, (b - a + 3 / 8) / 2, by linarith, by linarith⟩
    have hb1_zero_lo : ∀ t, t ≤ a - 5 / 16 → b1 t = 0 := fun t ht =>
      b1.zero_of_le_dist (by rw [Real.dist_eq]; linarith [neg_le_abs (t - (a - 3 / 16))])
    have hb1_zero_hi : ∀ t, a - 1 / 16 ≤ t → b1 t = 0 := fun t ht =>
      b1.zero_of_le_dist (by rw [Real.dist_eq]; linarith [le_abs_self (t - (a - 3 / 16))])
    have hb2_zero_lo : ∀ t, t ≤ a → b2 t = 0 := fun t ht =>
      b2.zero_of_le_dist (by
        rw [Real.dist_eq]
        change (b - a + 3 / 8) / 2 ≤ |t - (a + b + 3 / 8) / 2|
        linarith [neg_le_abs (t - (a + b + 3 / 8) / 2)])
    have hb2_zero_hi : ∀ t, b + 3 / 8 ≤ t → b2 t = 0 := fun t ht =>
      b2.zero_of_le_dist (by
        rw [Real.dist_eq]
        change (b - a + 3 / 8) / 2 ≤ |t - (a + b + 3 / 8) / 2|
        linarith [le_abs_self (t - (a + b + 3 / 8) / 2)])
    set I1 : ℝ := ∫ t in m..a, b1 t
    set I2 : ℝ := ∫ t in a..M, b2 t
    have hI1_pos : 0 < I1 := by
      have hcont : Continuous (b1 : ℝ → ℝ) := b1.continuous
      have hge : ∫ t in (a - 1 / 4)..(a - 1 / 8), b1 t ≤ ∫ t in m..a, b1 t := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) m (a - 1 / 4))
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (a - 1 / 4) (a - 1 / 8))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) m (a - 1 / 8))
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (a - 1 / 8) a)
        have hnn1 : 0 ≤ ∫ t in m..(a - 1 / 4), b1 t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => b1.nonneg)
        have hnn2 : 0 ≤ ∫ t in (a - 1 / 8)..a, b1 t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => b1.nonneg)
        linarith
      have heq1 : ∫ t in (a - 1 / 4)..(a - 1 / 8), b1 t = 1 / 8 := by
        have h1 : ∀ t ∈ Set.uIcc (a - 1 / 4) (a - 1 / 8), b1 t = 1 := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact b1.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            constructor <;> linarith [ht.1, ht.2])
        rw [intervalIntegral.integral_congr h1]
        simp; ring
      linarith
    have hI2_gt : b - a < I2 := by
      have hcont : Continuous (b2 : ℝ → ℝ) := b2.continuous
      have hge : ∫ t in (a + 1 / 8)..(b + 1 / 4), b2 t ≤ ∫ t in a..M, b2 t := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1 / 8))
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (a + 1 / 8) (b + 1 / 4))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (b + 1 / 4))
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (b + 1 / 4) M)
        have hnn1 : 0 ≤ ∫ t in a..(a + 1 / 8), b2 t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => b2.nonneg)
        have hnn2 : 0 ≤ ∫ t in (b + 1 / 4)..M, b2 t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => b2.nonneg)
        linarith
      have heq2 : ∫ t in (a + 1 / 8)..(b + 1 / 4), b2 t = b - a + 1 / 8 := by
        have h1 : ∀ t ∈ Set.uIcc (a + 1 / 8) (b + 1 / 4), b2 t = 1 := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact b2.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            change -((b - a + 1 / 8) / 2) ≤ t - (a + b + 3 / 8) / 2 ∧
              t - (a + b + 3 / 8) / 2 ≤ (b - a + 1 / 8) / 2
            constructor <;> linarith [ht.1, ht.2])
        rw [intervalIntegral.integral_congr h1]
        simp; ring
      linarith
    have hI2_pos : 0 < I2 := by linarith
    set c1 : ℝ := (b - a) / I1
    set c2 : ℝ := (b - a) / I2
    have hc1_pos : 0 < c1 := div_pos (sub_pos.mpr hab) hI1_pos
    have hc2_lt : c2 < 1 := (div_lt_one hI2_pos).mpr hI2_gt
    set w : ℝ → ℝ := fun t => 1 + c1 * b1 t - c2 * b2 t
    have hw_diff : ContDiff ℝ ∞ w :=
      (contDiff_const.add (contDiff_const.mul b1.contDiff)).sub (contDiff_const.mul b2.contDiff)
    have hw_pos : ∀ t, 0 < w t := by
      intro t
      have h1 : 0 ≤ c1 * b1 t := mul_nonneg hc1_pos.le b1.nonneg
      have h2 : c2 * b2 t ≤ c2 := by
        have hc2_nn : 0 ≤ c2 := div_nonneg (sub_pos.mpr hab).le hI2_pos.le
        nlinarith [b2.le_one (x := t)]
      dsimp [w]
      linarith
    set g : ℝ → ℝ := fun y => m + ∫ t in m..y, w t
    have hg_deriv : ∀ y, HasDerivAt g (w y) y := by
      intro y
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hw_diff.continuous.intervalIntegrable m y)
        (hw_diff.continuous.stronglyMeasurableAtFilter _ _)
        hw_diff.continuous.continuousAt
      have h2 := (hasDerivAt_const y m).add h1
      rwa [zero_add] at h2
    have hg_diff : ContDiff ℝ ∞ g := by
      rw [contDiff_infty]
      intro n
      cases n with
      | zero => exact contDiff_zero.mpr (show Differentiable ℝ g from fun y => (hg_deriv y).differentiableAt).continuous
      | succ k =>
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨fun y => (hg_deriv y).differentiableAt, fun h => by simp at h, ?_⟩
        have hd : deriv g = w := funext fun y => (hg_deriv y).deriv
        rw [hd]
        exact hw_diff.of_le (nat_le_infty k)
    refine ⟨g, hg_diff, fun y => by rw [(hg_deriv y).deriv]; exact hw_pos y, ?_, ?_, ?_⟩
    · intro y hy
      have hw1 : ∀ t ∈ Set.uIcc m y, w t = 1 := by
        intro t ht
        have ht_hi : t ≤ m + 1 / 8 := by
          rcases le_total m y with hmy | hym
          · rw [Set.uIcc_of_le hmy] at ht; linarith [ht.2]
          · rw [Set.uIcc_of_ge hym] at ht; linarith [ht.2]
        have hb10 : b1 t = 0 := hb1_zero_lo t (by linarith)
        have hb20 : b2 t = 0 := hb2_zero_lo t (by linarith)
        simp [w, hb10, hb20]
      simp only [g, intervalIntegral.integral_congr hw1, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      ring
    · intro y hy
      have hsplit1 : ∫ t in m..y, w t = (∫ t in m..a, w t) + (∫ t in a..M, w t) + (∫ t in M..y, w t) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hw_diff.continuous.intervalIntegrable (μ := MeasureTheory.volume) m a)
          (hw_diff.continuous.intervalIntegrable (μ := MeasureTheory.volume) a M)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hw_diff.continuous.intervalIntegrable (μ := MeasureTheory.volume) m M)
          (hw_diff.continuous.intervalIntegrable (μ := MeasureTheory.volume) M y)
        linarith
      have hma : ∫ t in m..a, w t = (a - m) + (b - a) := by
        have hcon : ∀ t ∈ Set.uIcc m a, w t = 1 + c1 * b1 t := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          simp [w, hb2_zero_lo t ht.2]
        rw [intervalIntegral.integral_congr hcon]
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable m a)
            ((b1.continuous.const_mul c1).intervalIntegrable m a),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul, mul_one, c1, I1]
        rw [div_mul_cancel₀ _ hI1_pos.ne']
      have haM : ∫ t in a..M, w t = (M - a) - (b - a) := by
        have hcon : ∀ t ∈ Set.uIcc a M, w t = 1 - c2 * b2 t := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          simp [w, hb1_zero_hi t (by linarith [ht.1])]
        rw [intervalIntegral.integral_congr hcon]
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a M)
            ((b2.continuous.const_mul c2).intervalIntegrable a M),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul, mul_one, c2, I2]
        rw [div_mul_cancel₀ _ hI2_pos.ne']
      have hMy : ∫ t in M..y, w t = y - M := by
        have hcon : ∀ t ∈ Set.uIcc M y, w t = 1 := by
          intro t ht
          have ht_lo : M - 1 / 8 ≤ t := by
            rcases le_total M y with hMy | hyM
            · rw [Set.uIcc_of_le hMy] at ht; linarith [ht.1]
            · rw [Set.uIcc_of_ge hyM] at ht; linarith [ht.1]
          simp [w, hb1_zero_hi t (by linarith), hb2_zero_hi t (by linarith)]
        rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const]
        simp
      dsimp [g]
      linarith
    · have hcon : ∀ t ∈ Set.uIcc m a, w t = 1 + c1 * b1 t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        simp [w, hb2_zero_lo t ht.2]
      dsimp [g]
      rw [intervalIntegral.integral_congr hcon]
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable m a)
          ((b1.continuous.const_mul c1).intervalIntegrable m a),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [smul_eq_mul, mul_one, c1, I1]
      rw [div_mul_cancel₀ _ hI1_pos.ne']
      ring
  · exact ⟨id, contDiff_id, fun _ => by simp, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  · -- Mirror case b < a
    have hm : m = b - 1 / 2 := by simp [m, min_eq_right hba.le]
    have hM : M = a + 1 / 2 := by simp [M, max_eq_left hba.le]
    let b1 : ContDiffBump ((b + a - 3 / 8) / 2) :=
      ⟨(a - b + 1 / 8) / 2, (a - b + 3 / 8) / 2, by linarith, by linarith⟩
    let b2 : ContDiffBump (a + 3 / 16) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
    have hb1_zero_lo : ∀ t, t ≤ b - 3 / 8 → b1 t = 0 := fun t ht =>
      b1.zero_of_le_dist (by
        rw [Real.dist_eq]
        change (a - b + 3 / 8) / 2 ≤ |t - (b + a - 3 / 8) / 2|
        linarith [neg_le_abs (t - (b + a - 3 / 8) / 2)])
    have hb1_zero_hi : ∀ t, a ≤ t → b1 t = 0 := fun t ht =>
      b1.zero_of_le_dist (by
        rw [Real.dist_eq]
        change (a - b + 3 / 8) / 2 ≤ |t - (b + a - 3 / 8) / 2|
        linarith [le_abs_self (t - (b + a - 3 / 8) / 2)])
    have hb2_zero_lo : ∀ t, t ≤ a + 1 / 16 → b2 t = 0 := fun t ht =>
      b2.zero_of_le_dist (by rw [Real.dist_eq]; linarith [neg_le_abs (t - (a + 3 / 16))])
    have hb2_zero_hi : ∀ t, a + 5 / 16 ≤ t → b2 t = 0 := fun t ht =>
      b2.zero_of_le_dist (by rw [Real.dist_eq]; linarith [le_abs_self (t - (a + 3 / 16))])
    set I1 : ℝ := ∫ t in m..a, b1 t
    set I2 : ℝ := ∫ t in a..M, b2 t
    have hI1_gt : a - b < I1 := by
      have hcont : Continuous (b1 : ℝ → ℝ) := b1.continuous
      have hge : ∫ t in (b - 1 / 4)..(a - 1 / 8), b1 t ≤ ∫ t in m..a, b1 t := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) m (b - 1 / 4))
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) (b - 1 / 4) (a - 1 / 8))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) m (a - 1 / 8))
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) (a - 1 / 8) a)
        have hnn1 : 0 ≤ ∫ t in m..(b - 1 / 4), b1 t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => b1.nonneg)
        have hnn2 : 0 ≤ ∫ t in (a - 1 / 8)..a, b1 t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => b1.nonneg)
        linarith
      have heq1 : ∫ t in (b - 1 / 4)..(a - 1 / 8), b1 t = a - b + 1 / 8 := by
        have h1 : ∀ t ∈ Set.uIcc (b - 1 / 4) (a - 1 / 8), b1 t = 1 := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact b1.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            change -((a - b + 1 / 8) / 2) ≤ t - (b + a - 3 / 8) / 2 ∧
              t - (b + a - 3 / 8) / 2 ≤ (a - b + 1 / 8) / 2
            constructor <;> linarith [ht.1, ht.2])
        rw [intervalIntegral.integral_congr h1]
        simp; ring
      linarith
    have hI2_pos : 0 < I2 := by
      have hcont : Continuous (b2 : ℝ → ℝ) := b2.continuous
      have hge : ∫ t in (a + 1 / 8)..(a + 1 / 4), b2 t ≤ ∫ t in a..M, b2 t := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1 / 8))
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) (a + 1 / 8) (a + 1 / 4))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1 / 4))
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) (a + 1 / 4) M)
        have hnn1 : 0 ≤ ∫ t in a..(a + 1 / 8), b2 t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => b2.nonneg)
        have hnn2 : 0 ≤ ∫ t in (a + 1 / 4)..M, b2 t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => b2.nonneg)
        linarith
      have heq2 : ∫ t in (a + 1 / 8)..(a + 1 / 4), b2 t = 1 / 8 := by
        have h1 : ∀ t ∈ Set.uIcc (a + 1 / 8) (a + 1 / 4), b2 t = 1 := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact b2.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            constructor <;> linarith [ht.1, ht.2])
        rw [intervalIntegral.integral_congr h1]
        simp; ring
      linarith
    have hI1_pos : 0 < I1 := by linarith
    set c1 : ℝ := (a - b) / I1
    set c2 : ℝ := (a - b) / I2
    have hc1_lt : c1 < 1 := (div_lt_one hI1_pos).mpr hI1_gt
    have hc2_pos : 0 < c2 := div_pos (sub_pos.mpr hba) hI2_pos
    set w : ℝ → ℝ := fun t => 1 - c1 * b1 t + c2 * b2 t
    have hw_diff : ContDiff ℝ ∞ w :=
      (contDiff_const.sub (contDiff_const.mul b1.contDiff)).add (contDiff_const.mul b2.contDiff)
    have hw_pos : ∀ t, 0 < w t := by
      intro t
      have h1 : c1 * b1 t ≤ c1 := by
        have hc1_nn : 0 ≤ c1 := div_nonneg (sub_pos.mpr hba).le hI1_pos.le
        nlinarith [b1.le_one (x := t)]
      have h2 : 0 ≤ c2 * b2 t := mul_nonneg hc2_pos.le b2.nonneg
      dsimp [w]
      linarith
    set g : ℝ → ℝ := fun y => m + ∫ t in m..y, w t
    have hg_deriv : ∀ y, HasDerivAt g (w y) y := by
      intro y
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hw_diff.continuous.intervalIntegrable m y)
        (hw_diff.continuous.stronglyMeasurableAtFilter _ _)
        hw_diff.continuous.continuousAt
      have h2 := (hasDerivAt_const y m).add h1
      rwa [zero_add] at h2
    have hg_diff : ContDiff ℝ ∞ g := by
      rw [contDiff_infty]
      intro n
      cases n with
      | zero => exact contDiff_zero.mpr (show Differentiable ℝ g from fun y => (hg_deriv y).differentiableAt).continuous
      | succ k =>
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨fun y => (hg_deriv y).differentiableAt, fun h => by simp at h, ?_⟩
        have hd : deriv g = w := funext fun y => (hg_deriv y).deriv
        rw [hd]
        exact hw_diff.of_le (nat_le_infty k)
    refine ⟨g, hg_diff, fun y => by rw [(hg_deriv y).deriv]; exact hw_pos y, ?_, ?_, ?_⟩
    · intro y hy
      have hw1 : ∀ t ∈ Set.uIcc m y, w t = 1 := by
        intro t ht
        have ht_hi : t ≤ m + 1 / 8 := by
          rcases le_total m y with hmy | hym
          · rw [Set.uIcc_of_le hmy] at ht; linarith [ht.2]
          · rw [Set.uIcc_of_ge hym] at ht; linarith [ht.2]
        simp [w, hb1_zero_lo t (by linarith), hb2_zero_lo t (by linarith)]
      simp only [g, intervalIntegral.integral_congr hw1, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      ring
    · intro y hy
      have hsplit1 : ∫ t in m..y, w t = (∫ t in m..a, w t) + (∫ t in a..M, w t) + (∫ t in M..y, w t) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hw_diff.continuous.intervalIntegrable (μ := MeasureTheory.volume) m a)
          (hw_diff.continuous.intervalIntegrable (μ := MeasureTheory.volume) a M)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hw_diff.continuous.intervalIntegrable (μ := MeasureTheory.volume) m M)
          (hw_diff.continuous.intervalIntegrable (μ := MeasureTheory.volume) M y)
        linarith
      have hma : ∫ t in m..a, w t = (a - m) - (a - b) := by
        have hcon : ∀ t ∈ Set.uIcc m a, w t = 1 - c1 * b1 t := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          simp [w, hb2_zero_lo t (by linarith [ht.2])]
        rw [intervalIntegral.integral_congr hcon]
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable m a)
            ((b1.continuous.const_mul c1).intervalIntegrable m a),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul, mul_one, c1, I1]
        rw [div_mul_cancel₀ _ hI1_pos.ne']
      have haM : ∫ t in a..M, w t = (M - a) + (a - b) := by
        have hcon : ∀ t ∈ Set.uIcc a M, w t = 1 + c2 * b2 t := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          simp [w, hb1_zero_hi t ht.1]
        rw [intervalIntegral.integral_congr hcon]
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable a M)
            ((b2.continuous.const_mul c2).intervalIntegrable a M),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul, mul_one, c2, I2]
        rw [div_mul_cancel₀ _ hI2_pos.ne']
      have hMy : ∫ t in M..y, w t = y - M := by
        have hcon : ∀ t ∈ Set.uIcc M y, w t = 1 := by
          intro t ht
          have ht_lo : M - 1 / 8 ≤ t := by
            rcases le_total M y with hMy | hyM
            · rw [Set.uIcc_of_le hMy] at ht; linarith [ht.1]
            · rw [Set.uIcc_of_ge hyM] at ht; linarith [ht.1]
          simp [w, hb1_zero_hi t (by linarith), hb2_zero_hi t (by linarith)]
        rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const]
        simp
      dsimp [g]
      linarith
    · have hcon : ∀ t ∈ Set.uIcc m a, w t = 1 - c1 * b1 t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        simp [w, hb2_zero_lo t (by linarith [ht.2])]
      dsimp [g]
      rw [intervalIntegral.integral_congr hcon]
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable m a)
          ((b1.continuous.const_mul c1).intervalIntegrable m a),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [smul_eq_mul, mul_one, c1, I1]
      rw [div_mul_cancel₀ _ hI1_pos.ne']
      ring

/-! ### Part 7: Lifting φ to SlabIso on MOpen -/

noncomputable def lowerTriEquiv (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(b / (a * c))) • ContinuousLinearMap.fst ℝ ℝ ℝ + c⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun ⟨x, y⟩ => by
      ext <;> simp <;> field_simp [ha, hc] <;> ring)
    (fun ⟨x, y⟩ => by
      ext <;> simp <;> field_simp [ha, hc] <;> ring)

instance instTrivialMulAction : MulAction ℝˣ MOpen where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma slabIso_MOpen (I J : Set ℝ) (hI : IsOpenInterval I) (hJ : IsOpenInterval J) :
    SlabIso (E := ℝ × ℝ) (G := ℝˣ) projF I J := by
  classical
  rcases exists_diffeo_intervals_dense hI hJ with
    ⟨φ, φ_inv, hφm, hφim, hφl, hφr, hφd, hφid, hφ', hφD⟩
  -- Bijection σ between {n | qSeq n ∈ I} and {n | qSeq n ∈ J}
  have hσ_ex : ∀ n : ℕ, qSeq n ∈ I → ∃ m : ℕ, φ (qSeq n) = qSeq m ∧ qSeq m ∈ J := by
    intro n hn
    have hmem : φ (qSeq n) ∈ J ∩ denseSet := by
      rw [← hφD]
      exact ⟨qSeq n, ⟨hn, ⟨n, rfl⟩⟩, rfl⟩
    rcases hmem.2 with ⟨m, hm⟩
    exact ⟨m, hm.symm, hm.symm ▸ hmem.1⟩
  let σ : ℕ → ℕ := fun n =>
    if h : qSeq n ∈ I then (hσ_ex n h).choose else 0
  have hσ_eq : ∀ n, qSeq n ∈ I → φ (qSeq n) = qSeq (σ n) := by
    intro n hn; simp only [σ, dif_pos hn]; exact (hσ_ex n hn).choose_spec.1
  have hσ_memJ : ∀ n, qSeq n ∈ I → qSeq (σ n) ∈ J := by
    intro n hn; simp only [σ, dif_pos hn]; exact (hσ_ex n hn).choose_spec.2
  have hσ_inj : ∀ m n, qSeq m ∈ I → qSeq n ∈ I → σ m = σ n → m = n := by
    intro m n hm hn hEq
    have h1 : φ (qSeq m) = φ (qSeq n) := by rw [hσ_eq m hm, hσ_eq n hn, hEq]
    have h2 : qSeq m = qSeq n := by
      calc qSeq m = φ_inv (φ (qSeq m)) := (hφl _ hm).symm
        _ = φ_inv (φ (qSeq n)) := by rw [h1]
        _ = qSeq n := hφl _ hn
    exact qSeq_injective h2
  have hσ_surj : ∀ m, qSeq m ∈ J → ∃ n, qSeq n ∈ I ∧ σ n = m := by
    intro m hmJ
    have hmem : qSeq m ∈ φ '' (I ∩ denseSet) := hφD ▸ ⟨hmJ, ⟨m, rfl⟩⟩
    rcases hmem with ⟨x, ⟨hxI, ⟨n, rfl⟩⟩, hxeq⟩
    refine ⟨n, hxI, qSeq_injective ?_⟩
    rw [← hσ_eq n hxI, hxeq]
  -- Heights and vertical intervals
  let loY : ℕ → ℝ := fun n => min (n : ℝ) (σ n : ℝ) - 1 / 2
  let hiY : ℕ → ℝ := fun n => max (n : ℝ) (σ n : ℝ) + 1 / 2
  have hlo_fin : ∀ R : ℝ, {n : ℕ | qSeq n ∈ I ∧ loY n ≤ R}.Finite := by
    intro R
    set K : ℕ := Nat.ceil (max 0 (R + 1 / 2)) + 1
    have h1 : {n : ℕ | n < K}.Finite := Set.finite_lt_nat K
    have h2 : {n : ℕ | qSeq n ∈ I ∧ σ n < K}.Finite := by
      refine Set.Finite.of_finite_image (f := σ) ((Set.finite_lt_nat K).subset ?_) ?_
      · rintro _ ⟨n, ⟨_, hlt⟩, rfl⟩; exact hlt
      · intro a ha b hb hab; exact hσ_inj a b ha.1 hb.1 hab
    refine (h1.union h2).subset ?_
    intro n ⟨hnI, hle⟩
    have hmin : min (n : ℝ) (σ n : ℝ) ≤ R + 1 / 2 := by dsimp [loY] at hle; linarith
    rcases min_le_iff.mp hmin with hna | hnb
    · left
      have : (n : ℝ) ≤ max 0 (R + 1 / 2) := le_trans hna (le_max_right _ _)
      have : n ≤ Nat.ceil (max 0 (R + 1 / 2)) := by exact_mod_cast le_trans this (Nat.le_ceil _)
      exact Nat.lt_succ_of_le this
    · right
      refine ⟨hnI, ?_⟩
      have : (σ n : ℝ) ≤ max 0 (R + 1 / 2) := le_trans hnb (le_max_right _ _)
      have : σ n ≤ Nat.ceil (max 0 (R + 1 / 2)) := by exact_mod_cast le_trans this (Nat.le_ceil _)
      exact Nat.lt_succ_of_le this
  -- Choose horizontal half-widths δ n > 0 so rectangles R n are pairwise disjoint and inside I
  have hδ_ex : ∀ n : ℕ, qSeq n ∈ I →
      ∃ δ : ℝ, 0 < δ ∧
        Set.Icc (qSeq n - δ) (qSeq n + δ) ⊆ I ∧
        ∀ k : ℕ, qSeq k ∈ I → k ≠ n → loY k ≤ hiY n → loY n ≤ hiY k →
          δ < |qSeq n - qSeq k| / 3 := by
    intro n hnI
    rcases Metric.isOpen_iff.mp hI.1 (qSeq n) hnI with ⟨ε, hε, hball⟩
    have hT_fin : {k : ℕ | qSeq k ∈ I ∧ k ≠ n ∧ loY k ≤ hiY n ∧ loY n ≤ hiY k}.Finite :=
      (hlo_fin (hiY n)).subset (fun k hk => ⟨hk.1, hk.2.2.1⟩)
    let T : Finset ℕ := hT_fin.toFinset
    by_cases hT : T.Nonempty
    · set dmin : ℝ := T.inf' hT (fun k => |qSeq n - qSeq k| / 3)
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        have hk' := hT_fin.mem_toFinset.mp hk
        exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (fun h => hk'.2.1 (qSeq_injective h).symm))) (by norm_num)
      refine ⟨min (ε / 2) (dmin / 2), lt_min (by positivity) (by positivity), ?_, ?_⟩
      · intro x hx
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hle : min (ε / 2) (dmin / 2) ≤ ε / 2 := min_le_left _ _
        constructor <;> linarith [hx.1, hx.2]
      · intro k hkI hne h1 h2
        have hkT : k ∈ T := hT_fin.mem_toFinset.mpr ⟨hkI, hne, h1, h2⟩
        have hle1 : min (ε / 2) (dmin / 2) ≤ dmin / 2 := min_le_right _ _
        have hle2 : dmin ≤ |qSeq n - qSeq k| / 3 := Finset.inf'_le _ hkT
        linarith
    · refine ⟨ε / 2, by positivity, ?_, ?_⟩
      · intro x hx
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      · intro k hkI hne h1 h2
        exfalso
        exact hT ⟨k, hT_fin.mem_toFinset.mpr ⟨hkI, hne, h1, h2⟩⟩
  let δ : ℕ → ℝ := fun n => if h : qSeq n ∈ I then (hδ_ex n h).choose else 1
  have hδ_pos : ∀ n, 0 < δ n := by
    intro n; by_cases h : qSeq n ∈ I
    · simp only [δ, dif_pos h]; exact (hδ_ex n h).choose_spec.1
    · simp only [δ, dif_neg h]; norm_num
  have hδ_sub : ∀ n, qSeq n ∈ I → Set.Icc (qSeq n - δ n) (qSeq n + δ n) ⊆ I := by
    intro n h; simp only [δ, dif_pos h]; exact (hδ_ex n h).choose_spec.2.1
  have hδ_sep : ∀ n k, qSeq n ∈ I → qSeq k ∈ I → k ≠ n →
      loY k ≤ hiY n → loY n ≤ hiY k → δ n < |qSeq n - qSeq k| / 3 := by
    intro n k hn hk hne h1 h2
    simp only [δ, dif_pos hn]
    exact (hδ_ex n hn).choose_spec.2.2 k hk hne h1 h2
  -- Rectangles R n
  let rect : ℕ → Set (ℝ × ℝ) := fun n =>
    Set.Icc (qSeq n - δ n) (qSeq n + δ n) ×ˢ Set.Icc (loY n) (hiY n)
  have hrect_disj : ∀ m n, qSeq m ∈ I → qSeq n ∈ I → m ≠ n → Disjoint (rect m) (rect n) := by
    intro m n hm hn hne
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ hxm hxn
    have h1 : loY n ≤ hiY m := le_trans hxn.2.1 hxm.2.2
    have h2 : loY m ≤ hiY n := le_trans hxm.2.1 hxn.2.2
    have hdm := hδ_sep m n hm hn hne.symm h1 h2
    have hdn := hδ_sep n m hn hm hne h2 h1
    have hxm' : |x - qSeq m| ≤ δ m := abs_le.mpr ⟨by linarith [hxm.1.1], by linarith [hxm.1.2]⟩
    have hxn' : |x - qSeq n| ≤ δ n := abs_le.mpr ⟨by linarith [hxn.1.1], by linarith [hxn.1.2]⟩
    have htri : |qSeq m - qSeq n| ≤ |x - qSeq m| + |x - qSeq n| := by
      have : qSeq m - qSeq n = -(x - qSeq m) + (x - qSeq n) := by ring
      rw [this]
      exact le_trans (abs_add_le _ _) (by rw [abs_neg])
    have hpos : 0 < |qSeq m - qSeq n| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (qSeq_injective h)))
    rw [abs_sub_comm] at hdn
    linarith
  -- Vertical diffeomorphisms g n and local maps hLoc n
  have hg_ex : ∀ n : ℕ, ∃ g : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧
      (∀ y, y ≤ loY n + 1 / 8 → g y = y) ∧
      (∀ y, hiY n - 1 / 8 ≤ y → g y = y) ∧
      g (n : ℝ) = (σ n : ℝ) := fun n => exists_vertical_bump_diffeo (n : ℝ) (σ n : ℝ)
  let gFun : ℕ → ℝ → ℝ := fun n => (hg_ex n).choose
  have hg_diff : ∀ n, ContDiff ℝ ∞ (gFun n) := fun n => (hg_ex n).choose_spec.1
  have hg_pos : ∀ n y, 0 < deriv (gFun n) y := fun n => (hg_ex n).choose_spec.2.1
  have hg_lo : ∀ n y, y ≤ loY n + 1 / 8 → gFun n y = y := fun n => (hg_ex n).choose_spec.2.2.1
  have hg_hi : ∀ n y, hiY n - 1 / 8 ≤ y → gFun n y = y := fun n => (hg_ex n).choose_spec.2.2.2.1
  have hg_hit : ∀ n, gFun n (n : ℝ) = (σ n : ℝ) := fun n => (hg_ex n).choose_spec.2.2.2.2
  let hLoc : ℕ → ℝ × ℝ → ℝ := fun n p =>
    (1 - bump0 ((p.1 - qSeq n) / δ n)) * p.2 + bump0 ((p.1 - qSeq n) / δ n) * gFun n p.2
  have hhLoc_diff : ∀ n, ContDiff ℝ ∞ (hLoc n) := by
    intro n
    have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bump0 ((p.1 - qSeq n) / δ n)) :=
      bump0_contDiff.comp (((contDiff_fst.sub contDiff_const).div_const (δ n)))
    exact ((contDiff_const.sub hb).mul contDiff_snd).add
      (hb.mul ((hg_diff n).comp contDiff_snd))
  have hhLoc_eq_snd : ∀ n (p : ℝ × ℝ),
      (δ n ≤ |p.1 - qSeq n| ∨ p.2 ≤ loY n + 1 / 8 ∨ hiY n - 1 / 8 ≤ p.2) →
      hLoc n p = p.2 := by
    intro n p hcond
    rcases hcond with hx | hy1 | hy2
    · have hb : bump0 ((p.1 - qSeq n) / δ n) = 0 := by
        apply bump0_zero_of_one_le_abs
        rw [abs_div, abs_of_pos (hδ_pos n), one_le_div (hδ_pos n)]
        exact hx
      simp [hLoc, hb]
    · simp [hLoc, hg_lo n p.2 hy1]; ring
    · simp [hLoc, hg_hi n p.2 hy2]; ring
  have hhLoc_deriv_y : ∀ n (x y : ℝ),
      HasDerivAt (fun t => hLoc n (x, t))
        ((1 - bump0 ((x - qSeq n) / δ n)) + bump0 ((x - qSeq n) / δ n) * deriv (gFun n) y) y ∧
      0 < (1 - bump0 ((x - qSeq n) / δ n)) + bump0 ((x - qSeq n) / δ n) * deriv (gFun n) y := by
    intro n x y
    have hd1 : HasDerivAt (fun t => (1 - bump0 ((x - qSeq n) / δ n)) * t)
        (1 - bump0 ((x - qSeq n) / δ n)) y := by
      simpa using (hasDerivAt_id y).const_mul (1 - bump0 ((x - qSeq n) / δ n))
    have hd2 : HasDerivAt (fun t => bump0 ((x - qSeq n) / δ n) * gFun n t)
        (bump0 ((x - qSeq n) / δ n) * deriv (gFun n) y) y :=
      (((hg_diff n).differentiable (by simp) y).hasDerivAt).const_mul _
    refine ⟨hd1.add hd2, ?_⟩
    have hb0 : 0 ≤ bump0 ((x - qSeq n) / δ n) := bump0.nonneg
    have hb1 : bump0 ((x - qSeq n) / δ n) ≤ 1 := bump0.le_one
    have hg' : 0 < deriv (gFun n) y := hg_pos n y
    rcases eq_or_lt_of_le hb0 with h0 | hpos
    · rw [← h0]; norm_num
    · nlinarith
  have hhLoc_maps_Icc : ∀ n x y, y ∈ Set.Icc (loY n) (hiY n) ↔
      hLoc n (x, y) ∈ Set.Icc (loY n) (hiY n) := by
    intro n x y
    have hsm : StrictMono (fun t => hLoc n (x, t)) :=
      strictMono_of_deriv_pos fun t => by
        rw [(hhLoc_deriv_y n x t).1.deriv]; exact (hhLoc_deriv_y n x t).2
    have hlo : hLoc n (x, loY n) = loY n :=
      hhLoc_eq_snd n (x, loY n) (Or.inr (Or.inl (by linarith)))
    have hhi : hLoc n (x, hiY n) = hiY n :=
      hhLoc_eq_snd n (x, hiY n) (Or.inr (Or.inr (by linarith)))
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hlo ▸ hsm.monotone h1, hhi ▸ hsm.monotone h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hsm.le_iff_le.mp (hlo.symm ▸ h1), hsm.le_iff_le.mp (hhi.symm ▸ h2)⟩
  -- Global vertical function h on ℝ × ℝ
  let hGlob : ℝ × ℝ → ℝ := fun p =>
    if h : ∃ n, qSeq n ∈ I ∧ p ∈ rect n then hLoc h.choose p else p.2
  have hhGlob_rect : ∀ n, qSeq n ∈ I → ∀ p ∈ rect n, hGlob p = hLoc n p := by
    intro n hnI p hp
    have hex : ∃ m, qSeq m ∈ I ∧ p ∈ rect m := ⟨n, hnI, hp⟩
    simp only [hGlob, dif_pos hex]
    have huniq : hex.choose = n := by
      by_contra hne
      exact Set.disjoint_left.mp (hrect_disj _ _ hex.choose_spec.1 hnI hne)
        hex.choose_spec.2 hp
    rw [huniq]
  have hhGlob_outside : ∀ p, (∀ n, qSeq n ∈ I → p ∉ rect n) → hGlob p = p.2 := by
    intro p hp
    have hnot : ¬ ∃ n, qSeq n ∈ I ∧ p ∈ rect n := by
      rintro ⟨n, hn, hmem⟩; exact hp n hn hmem
    simp [hGlob, hnot]
  have hhGlob_local : ∀ p : ℝ × ℝ,
      (∀ᶠ z in 𝓝 p, hGlob z = z.2) ∨ (∃ n, qSeq n ∈ I ∧ ∀ᶠ z in 𝓝 p, hGlob z = hLoc n z) := by
    intro p
    have hfin : {n : ℕ | qSeq n ∈ I ∧ loY n ≤ p.2 + 1}.Finite := hlo_fin (p.2 + 1)
    have hclosed : ∀ n, IsClosed (rect n) := fun n => isClosed_Icc.prod isClosed_Icc
    by_cases hex : ∃ n, qSeq n ∈ I ∧ p ∈ rect n
    · rcases hex with ⟨n, hnI, hpn⟩
      right; refine ⟨n, hnI, ?_⟩
      set S_other : Set (ℝ × ℝ) := ⋃ k ∈ ({k : ℕ | qSeq k ∈ I ∧ loY k ≤ p.2 + 1} \ {n}), rect k
      have hS_closed : IsClosed S_other :=
        (hfin.subset diff_subset).isClosed_biUnion (fun k _ => hclosed k)
      have hp_not_S : p ∉ S_other := by
        simp only [S_other, Set.mem_iUnion, Set.mem_diff, Set.mem_singleton_iff]
        rintro ⟨k, ⟨⟨hkI, _⟩, hne⟩, hpk⟩
        exact Set.disjoint_left.mp (hrect_disj k n hkI hnI hne) hpk hpn
      have hopen : IsOpen ({z : ℝ × ℝ | z.2 < p.2 + 1} ∩ S_otherᶜ) :=
        (isOpen_lt continuous_snd continuous_const).inter hS_closed.isOpen_compl
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨by simp, hp_not_S⟩) ?_
      intro z ⟨hz_lt, hz_not_S⟩
      by_cases hzn : z ∈ rect n
      · exact hhGlob_rect n hnI z hzn
      · have hz_none : ∀ k, qSeq k ∈ I → z ∉ rect k := by
          intro k hkI hzk
          by_cases hkn : k = n
          · exact hzn (hkn ▸ hzk)
          · have hlo : loY k ≤ p.2 + 1 := le_trans hzk.2.1 hz_lt.le
            exact hz_not_S (Set.mem_biUnion (⟨⟨hkI, hlo⟩, hkn⟩) hzk)
        show hGlob z = hLoc n z
        rw [hhGlob_outside z hz_none]
        symm
        apply hhLoc_eq_snd n z
        simp only [rect, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hzn
        rcases hzn with (h1 | h2) | (h3 | h4)
        · left; exact le_trans (by linarith) (neg_le_abs _)
        · left; exact le_trans (by linarith) (le_abs_self _)
        · right; left; linarith
        · right; right; linarith
    · left
      set S_all : Set (ℝ × ℝ) := ⋃ k ∈ {k : ℕ | qSeq k ∈ I ∧ loY k ≤ p.2 + 1}, rect k
      have hS_closed : IsClosed S_all := hfin.isClosed_biUnion (fun k _ => hclosed k)
      have hp_not_S : p ∉ S_all := by
        simp only [S_all, Set.mem_iUnion]
        rintro ⟨k, ⟨hkI, _⟩, hpk⟩
        exact hex ⟨k, hkI, hpk⟩
      have hopen : IsOpen ({z : ℝ × ℝ | z.2 < p.2 + 1} ∩ S_allᶜ) :=
        (isOpen_lt continuous_snd continuous_const).inter hS_closed.isOpen_compl
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨by simp, hp_not_S⟩) ?_
      intro z ⟨hz_lt, hz_not_S⟩
      apply hhGlob_outside
      intro k hkI hzk
      exact hz_not_S (Set.mem_biUnion ⟨hkI, le_trans hzk.2.1 hz_lt.le⟩ hzk)
  have hhGlob_diff : ContDiff ℝ ∞ hGlob := by
    rw [contDiff_iff_contDiffAt]
    intro p
    rcases hhGlob_local p with heq | ⟨n, _, heq⟩
    · exact contDiffAt_snd.congr_of_eventuallyEq heq
    · exact (hhLoc_diff n).contDiffAt.congr_of_eventuallyEq heq
  have hhGlob_deriv_y_pos : ∀ x y, 0 < deriv (fun t => hGlob (x, t)) y := by
    intro x y
    rcases hhGlob_local (x, y) with heq | ⟨n, _, heq⟩
    · have heq1 : (fun t => hGlob (x, t)) =ᶠ[𝓝 y] id := by
        have hcont : ContinuousAt (fun t : ℝ => (x, t)) y :=
          continuousAt_const.prodMk continuousAt_id
        exact hcont.eventually heq
      rw [heq1.deriv_eq, deriv_id']
      norm_num
    · have heq1 : (fun t => hGlob (x, t)) =ᶠ[𝓝 y] (fun t => hLoc n (x, t)) := by
        have hcont : ContinuousAt (fun t : ℝ => (x, t)) y :=
          continuousAt_const.prodMk continuousAt_id
        exact hcont.eventually heq
      rw [heq1.deriv_eq, (hhLoc_deriv_y n x y).1.deriv]
      exact (hhLoc_deriv_y n x y).2
  have hhGlob_bij_y : ∀ x, Function.Bijective (fun y => hGlob (x, y)) := by
    intro x
    have hsm : StrictMono (fun y => hGlob (x, y)) :=
      strictMono_of_deriv_pos (hhGlob_deriv_y_pos x)
    refine ⟨hsm.injective, ?_⟩
    intro w
    by_cases hex : ∃ n, qSeq n ∈ I ∧ (x, w) ∈ rect n
    · rcases hex with ⟨n, hnI, hwn⟩
      have hsm_loc : StrictMono (fun t => hLoc n (x, t)) :=
        strictMono_of_deriv_pos fun t => by
          rw [(hhLoc_deriv_y n x t).1.deriv]; exact (hhLoc_deriv_y n x t).2
      have hcont_loc : Continuous (fun t => hLoc n (x, t)) :=
        (hhLoc_diff n).continuous.comp (continuous_const.prodMk continuous_id)
      have hlo : hLoc n (x, loY n) = loY n :=
        hhLoc_eq_snd n (x, loY n) (Or.inr (Or.inl (by linarith)))
      have hhi : hLoc n (x, hiY n) = hiY n :=
        hhLoc_eq_snd n (x, hiY n) (Or.inr (Or.inr (by linarith)))
      have hmem : w ∈ Set.Icc (hLoc n (x, loY n)) (hLoc n (x, hiY n)) := by
        rw [hlo, hhi]; exact hwn.2
      have hle_lh : loY n ≤ hiY n := by
        dsimp [loY, hiY]; linarith [min_le_max (a := (n : ℝ)) (b := (σ n : ℝ))]
      rcases intermediate_value_Icc hle_lh hcont_loc.continuousOn hmem with ⟨y, hyIcc, hyw⟩
      refine ⟨y, ?_⟩
      show hGlob (x, y) = w
      rw [hhGlob_rect n hnI (x, y) ⟨hwn.1, hyIcc⟩]
      exact hyw
    · refine ⟨w, hhGlob_outside (x, w) fun n hn hmem => hex ⟨n, hn, hmem⟩⟩
  -- Define F : ℝ × ℝ → ℝ × ℝ and its inverse F_inv on J ×ˢ univ
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (φ p.1, hGlob p)
  have hF_maps : MapsTo F (I ×ˢ Set.univ) (J ×ˢ Set.univ) :=
    fun p hp => ⟨hφm hp.1, trivial⟩
  have hF_diff : ContDiffOn ℝ ∞ F (I ×ˢ Set.univ) :=
    (hφd.comp contDiffOn_fst (fun p hp => hp.1)).prodMk hhGlob_diff.contDiffOn
  let hInv : ℝ → ℝ → ℝ := fun x => (Equiv.ofBijective _ (hhGlob_bij_y x)).symm
  let F_inv : ℝ × ℝ → ℝ × ℝ := fun p => (φ_inv p.1, hInv (φ_inv p.1) p.2)
  have hFinv_maps : MapsTo F_inv (J ×ˢ Set.univ) (I ×ˢ Set.univ) :=
    fun p hp => ⟨hφim hp.1, trivial⟩
  have hF_left : ∀ p ∈ I ×ˢ Set.univ, F_inv (F p) = p := by
    rintro ⟨x, y⟩ ⟨hxI, _⟩
    dsimp [F, F_inv]
    rw [hφl x hxI]
    exact Prod.ext rfl ((Equiv.ofBijective _ (hhGlob_bij_y x)).symm_apply_apply y)
  have hF_right : ∀ p ∈ J ×ˢ Set.univ, F (F_inv p) = p := by
    rintro ⟨u, v⟩ ⟨huJ, _⟩
    dsimp [F, F_inv]
    rw [hφr u huJ]
    exact Prod.ext rfl ((Equiv.ofBijective _ (hhGlob_bij_y (φ_inv u))).apply_symm_apply v)
  have hFinv_diff : ContDiffOn ℝ ∞ F_inv (J ×ˢ Set.univ) := by
    refine contDiffOn_inv_of_fderiv_equiv (hI.1.prod isOpen_univ) (hJ.1.prod isOpen_univ)
      hF_diff hFinv_maps hF_left hF_right ?_
    rintro ⟨x, y⟩ ⟨hxI, _⟩
    have hdφ : HasDerivAt φ (deriv φ x) x :=
      ((hφd.contDiffAt (hI.1.mem_nhds hxI)).differentiableAt (by simp)).hasDerivAt
    have hdh : HasFDerivAt hGlob (fderiv ℝ hGlob (x, y)) (x, y) :=
      (hhGlob_diff.differentiable (by simp) (x, y)).hasFDerivAt
    set a : ℝ := deriv φ x
    set b : ℝ := fderiv ℝ hGlob (x, y) (1, 0)
    set c : ℝ := fderiv ℝ hGlob (x, y) (0, 1)
    have hc_eq : c = deriv (fun t => hGlob (x, t)) y := by
      have h1 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      exact (hdh.comp_hasDerivAt y h1).deriv.symm
    have hc_ne : c ≠ 0 := by rw [hc_eq]; exact (hhGlob_deriv_y_pos x y).ne'
    have ha_ne : a ≠ 0 := hφ' x hxI
    refine ⟨lowerTriEquiv a b c ha_ne hc_ne, ?_⟩
    have hf1 : HasFDerivAt (fun p : ℝ × ℝ => φ p.1)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
      have h := hdφ.hasFDerivAt.comp (x, y) (hasFDerivAt_fst (𝕜 := ℝ))
      have heq : (ContinuousLinearMap.toSpanSingleton ℝ a).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) = a • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp [mul_comm]
      rwa [heq] at h
    have hf2 : HasFDerivAt hGlob
        (b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
      have heq : fderiv ℝ hGlob (x, y) =
          b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
        have hdecomp : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        conv_lhs => rw [hdecomp, map_add, map_smul, map_smul]
        simp [b, c, mul_comm]
      rwa [heq] at hdh
    exact hf1.prodMk hf2
  -- F preserves punctureSet
  have hF_puncture : ∀ p ∈ I ×ˢ Set.univ, F p ∈ punctureSet ↔ p ∈ punctureSet := by
    rintro ⟨x, y⟩ ⟨hxI, _⟩
    constructor
    · rintro ⟨m, hm⟩
      have hm1 : φ x = qSeq m := congrArg Prod.fst hm
      have hm2 : hGlob (x, y) = (m : ℝ) := congrArg Prod.snd hm
      have hmJ : qSeq m ∈ J := hm1 ▸ hφm hxI
      rcases hσ_surj m hmJ with ⟨n, hnI, hσn⟩
      have hx_eq : x = qSeq n := by
        calc x = φ_inv (φ x) := (hφl x hxI).symm
          _ = φ_inv (qSeq m) := by rw [hm1]
          _ = φ_inv (φ (qSeq n)) := by rw [hσ_eq n hnI, hσn]
          _ = qSeq n := hφl _ hnI
      have hn_mem : (qSeq n, (n : ℝ)) ∈ rect n := by
        refine ⟨⟨by linarith [hδ_pos n], by linarith [hδ_pos n]⟩,
          ⟨by dsimp [loY]; linarith [min_le_left (n : ℝ) (σ n : ℝ)],
           by dsimp [hiY]; linarith [le_max_left (n : ℝ) (σ n : ℝ)]⟩⟩
      have hval_n : hGlob (qSeq n, (n : ℝ)) = (m : ℝ) := by
        rw [hhGlob_rect n hnI _ hn_mem]
        simp [hLoc, bump0_one_of_abs_le (show |(0 : ℝ)| ≤ 1 / 2 by norm_num), hg_hit n, hσn]
      have hy_eq : y = (n : ℝ) :=
        (hhGlob_bij_y (qSeq n)).1 (calc hGlob (qSeq n, y) = hGlob (x, y) := by rw [hx_eq]
          _ = (m : ℝ) := hm2
          _ = hGlob (qSeq n, (n : ℝ)) := hval_n.symm)
      exact ⟨n, Prod.ext hx_eq hy_eq⟩
    · rintro ⟨n, hn⟩
      have hx_eq : x = qSeq n := congrArg Prod.fst hn
      have hy_eq : y = (n : ℝ) := congrArg Prod.snd hn
      subst hx_eq; subst hy_eq
      have hn_mem : (qSeq n, (n : ℝ)) ∈ rect n := by
        refine ⟨⟨by linarith [hδ_pos n], by linarith [hδ_pos n]⟩,
          ⟨by dsimp [loY]; linarith [min_le_left (n : ℝ) (σ n : ℝ)],
           by dsimp [hiY]; linarith [le_max_left (n : ℝ) (σ n : ℝ)]⟩⟩
      refine ⟨σ n, Prod.ext (hσ_eq n hxI) ?_⟩
      dsimp only [F]
      rw [hhGlob_rect n hxI _ hn_mem]
      simp [hLoc, bump0_one_of_abs_le (show |(0 : ℝ)| ≤ 1 / 2 by norm_num), hg_hit n]
  -- Define Φ, Ψ : MOpen → MOpen
  let Φ : MOpen → MOpen := fun p =>
    if h : p.1.1 ∈ I then
      ⟨F p.1, fun hC => p.2 ((hF_puncture p.1 ⟨h, trivial⟩).mp hC)⟩
    else p
  let Ψ : MOpen → MOpen := fun p =>
    if h : p.1.1 ∈ J then
      ⟨F_inv p.1, fun hC => p.2 (by
        have h1 := (hF_puncture (F_inv p.1) (hFinv_maps ⟨h, trivial⟩)).mpr hC
        rwa [hF_right p.1 ⟨h, trivial⟩] at h1)⟩
    else p
  refine ⟨Φ, Ψ, φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hφm, hφd, ?_⟩
  · intro p hp
    have hp' : p.1.1 ∈ I := hp
    show (Φ p).1.1 ∈ J
    simp only [Φ, dif_pos hp', F]
    exact hφm hp'
  · intro p hp
    have hp' : p.1.1 ∈ J := hp
    show (Ψ p).1.1 ∈ I
    simp only [Ψ, dif_pos hp', F_inv]
    exact hφim hp'
  · intro p hp
    have hp' : p.1.1 ∈ I := hp
    have hFpJ : (F p.1).1 ∈ J := hφm hp'
    apply Subtype.ext
    simp only [Ψ, Φ, dif_pos hp', dif_pos hFpJ]
    exact hF_left p.1 ⟨hp', trivial⟩
  · intro p hp
    have hp' : p.1.1 ∈ J := hp
    have hFinvpI : (F_inv p.1).1 ∈ I := hφim hp'
    apply Subtype.ext
    simp only [Φ, Ψ, dif_pos hp', dif_pos hFinvpI]
    exact hF_right p.1 ⟨hp', trivial⟩
  · intro p hp
    have hopen : IsOpen (projF ⁻¹' I) :=
      hI.1.preimage (continuous_fst.comp continuous_subtype_val)
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff MOpen Φ p]
    have heq : ((Subtype.val : MOpen → ℝ × ℝ) ∘ Φ) =ᶠ[𝓝 p] (F ∘ Subtype.val) := by
      filter_upwards [hopen.mem_nhds hp] with z hz
      have hz' : z.1.1 ∈ I := hz
      simp only [Function.comp, Φ, dif_pos hz']
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have hFat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ F p.1 :=
      (hF_diff.contDiffAt ((hI.1.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).contMDiffAt
    exact hFat.comp p (contMDiff_subtype_val.contMDiffAt)
  · intro p hp
    have hopen : IsOpen (projF ⁻¹' J) :=
      hJ.1.preimage (continuous_fst.comp continuous_subtype_val)
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff MOpen Ψ p]
    have heq : ((Subtype.val : MOpen → ℝ × ℝ) ∘ Ψ) =ᶠ[𝓝 p] (F_inv ∘ Subtype.val) := by
      filter_upwards [hopen.mem_nhds hp] with z hz
      have hz' : z.1.1 ∈ J := hz
      simp only [Function.comp, Ψ, dif_pos hz']
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have hFat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ F_inv p.1 :=
      (hFinv_diff.contDiffAt ((hJ.1.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).contMDiffAt
    exact hFat.comp p (contMDiff_subtype_val.contMDiffAt)
  · intro g p _; rfl
  · intro p hp
    have hp' : p.1.1 ∈ I := hp
    show (Φ p).1.1 = φ p.1.1
    simp only [Φ, dif_pos hp', F]

end OMA.P_mo_352937

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352937.main) := by
  intro hmain
  haveI : ConnectedSpace OMA.P_mo_352937.MOpen := OMA.P_mo_352937.connectedSpace_MOpen
  haveI : SecondCountableTopology ℝˣ :=
    (Units.isEmbedding_embedProduct (M := ℝ)).isInducing.secondCountableTopology
  have hact : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝˣ × OMA.P_mo_352937.MOpen => p.1 • p.2) := contMDiff_snd
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ OMA.P_mo_352937.projF :=
    contDiff_fst.contMDiff.comp contMDiff_subtype_val
  have hinv : ∀ (g : ℝˣ) (x : OMA.P_mo_352937.MOpen),
      OMA.P_mo_352937.projF (g • x) = OMA.P_mo_352937.projF x := fun _ _ => rfl
  have hflow := hmain (ℝ × ℝ) OMA.P_mo_352937.MOpen ℝ ℝˣ hact
    OMA.P_mo_352937.projF hf hinv OMA.P_mo_352937.slabIso_MOpen
  rcases hflow with ⟨Fl, hFl1, hFl2, hFl3, hFl4, _⟩
  exact OMA.P_mo_352937.no_global_flow ⟨Fl, hFl1, hFl2, hFl3, hFl4⟩
