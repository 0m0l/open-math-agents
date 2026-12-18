import OMAStatements.S_mo_418244

/- Crux (one arch).
For every continuous injective F : ℝ × ℝ → ℝ × ℝ such that
∀ z : ℝ × ℝ, 0 < z.2 → 0 < (F z).2, every a : ℝ with 0 ≤ a,
and every ε : ℝ with 0 < ε, there exists a continuous injective
G : ℝ × ℝ → ℝ × ℝ such that
  (∀ z : ℝ × ℝ, 0 < z.2 → 0 < (G z).2),
  (∀ x : ℝ, x ≤ a ∨ a + 1 ≤ x → G (x,0) = F (x,0)),
  (∀ x : ℝ, a < x → x < a + 1 → 0 < (G (x,0)).2), and
  (∀ x : ℝ, x ∈ Set.Icc 0 a → ∃ t : ℝ, t ∈ Set.Icc a (a + 1) ∧
    dist (G (t,0)) (F (x,0)) < ε).
-/

open Set Filter Topology OMA.S_mo_418244

noncomputable section

private abbrev Plane := ℝ × ℝ

private def Upper (F : Plane → Plane) : Prop :=
  Continuous F ∧ Function.Injective F ∧ ∀ z : Plane, 0 < z.2 → 0 < (F z).2

private theorem oneArch (F : Plane → Plane) (hF : Upper F)
    (a : ℝ) (ha : 0 ≤ a) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Plane → Plane, Upper G ∧
      (∀ x : ℝ, x ≤ a ∨ a + 1 ≤ x → G (x, 0) = F (x, 0)) ∧
      (∀ x : ℝ, a < x → x < a + 1 → 0 < (G (x, 0)).2) ∧
      (∀ x ∈ Icc 0 a, ∃ t ∈ Icc a (a + 1), dist (G (t, 0)) (F (x, 0)) < ε) := by
  let K : Set Plane := Icc 0 a ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hF.1.continuousOn) ε hε
  let η := min 1 δ
  have hη : 0 < η := lt_min zero_lt_one hδ
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηδ : η ≤ δ := min_le_right _ _
  let b (x : ℝ) := max 0 (min (x - a) (a + 1 - x))
  have hb : Continuous b := by
    dsimp [b]
    fun_prop
  have hb₀ (x : ℝ) : 0 ≤ b x := le_max_left _ _
  let c := 2 * a + 2
  let liftY (z : Plane) := z.2 + b z.1
  have hliftY : Continuous liftY := continuous_snd.add (hb.comp continuous_fst)
  let P (z : Plane) : Plane := (z.1 - c * liftY z, η * liftY z)
  have hP : Continuous P :=
    (continuous_fst.sub (continuous_const.mul hliftY)).prodMk
      (continuous_const.mul hliftY)
  have hPinj : Function.Injective P := by
    intro z w h
    have hy : liftY z = liftY w :=
      mul_left_cancel₀ hη.ne' (congrArg Prod.snd h)
    have hx : z.1 = w.1 := by
      have hfirst := congrArg Prod.fst h
      change z.1 - c * liftY z = w.1 - c * liftY w at hfirst
      rw [hy] at hfirst
      exact sub_left_inj.mp hfirst
    apply Prod.ext hx
    change z.2 + b z.1 = w.2 + b w.1 at hy
    rw [hx] at hy
    exact add_right_cancel hy
  refine ⟨F ∘ P, ⟨hF.1.comp hP, hF.2.1.comp hPinj, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    exact hF.2.2 (P z) (mul_pos hη (add_pos_of_pos_of_nonneg hz (hb₀ z.1)))
  · intro x hx
    have hbx : b x = 0 := by
      apply max_eq_left
      rcases hx with hx | hx
      · exact (min_le_left _ _).trans (sub_nonpos.mpr hx)
      · exact (min_le_right _ _).trans (sub_nonpos.mpr hx)
    simp [P, liftY, hbx]
  · intro x hx hx'
    apply hF.2.2
    exact mul_pos hη (by
      simpa [liftY, b] using
        (lt_min (sub_pos.mpr hx) (sub_pos.mpr hx')).trans_le (le_max_right (0 : ℝ) _))
  · intro x hx
    let d := (a - x) / (2 * a + 1)
    have hd₀ : 0 ≤ d := div_nonneg (sub_nonneg.mpr hx.2) (by linarith)
    have hd₁ : d ≤ 1 / 2 := by
      apply (div_le_iff₀ (show 0 < 2 * a + 1 by linarith)).2
      linarith [hx.1]
    have heq : (2 * a + 1) * d = a - x := by
      dsimp [d]
      rw [mul_comm, div_mul_cancel₀ _ (by linarith : 2 * a + 1 ≠ 0)]
    have hb' : b (a + d) = d := by
      dsimp [b]
      rw [show a + d - a = d by ring, min_eq_left (by linarith), max_eq_right hd₀]
    have hxy : P (a + d, 0) = (x, η * d) := by
      apply Prod.ext
      · change a + d - c * (0 + b (a + d)) = x
        rw [hb', zero_add]
        dsimp [c]
        nlinarith only [heq]
      · simp [P, liftY, hb']
    have hyd₀ : 0 ≤ η * d := mul_nonneg hη.le hd₀
    have hyd₁ : η * d ≤ η / 2 := by linarith [mul_le_mul_of_nonneg_left hd₁ hη.le]
    refine ⟨a + d, ⟨by linarith, by linarith⟩, ?_⟩
    change dist (F (P (a + d, 0))) (F (x, 0)) < ε
    rw [hxy]
    apply hclose (x, η * d) ⟨hx, hyd₀, by linarith⟩ (x, 0) ⟨hx, le_rfl, zero_le_one⟩
    rw [dist_prod_same_left, Real.dist_eq, sub_zero, abs_of_nonneg hyd₀]
    linarith

private def start (p n : ℕ) : ℝ := 2 * (n : ℝ) + p

private theorem start_nonneg (p n : ℕ) : 0 ≤ start p n := by
  unfold start
  positivity

private theorem le_start (p n : ℕ) : (n : ℝ) ≤ start p n := by
  unfold start
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) p]

private theorem start_mono (p : ℕ) : Monotone (start p) := by
  intro m n hmn
  unfold start
  gcongr

private theorem start_succ (p n : ℕ) : start p (n + 1) = start p n + 2 := by
  simp [start, Nat.cast_succ]
  ring

private def accuracy (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem accuracy_pos (n : ℕ) : 0 < accuracy n := by
  unfold accuracy
  positivity

private def extend (p n : ℕ) (F : {F : Plane → Plane // Upper F}) :
    {G : Plane → Plane // Upper G} :=
  let h := oneArch F.1 F.2 (start p n) (start_nonneg p n) (accuracy n) (accuracy_pos n)
  ⟨h.choose, h.choose_spec.1⟩

private def stage (p : ℕ) : ℕ → {F : Plane → Plane // Upper F}
  | 0 => ⟨id, continuous_id, Function.injective_id, fun _ h => h⟩
  | n + 1 => extend p n (stage p n)

private theorem stage_step (p n : ℕ) :
    (∀ x : ℝ, x ≤ start p n ∨ start p n + 1 ≤ x →
      (stage p (n + 1)).1 (x, 0) = (stage p n).1 (x, 0)) ∧
    (∀ x : ℝ, start p n < x → x < start p n + 1 →
      0 < ((stage p (n + 1)).1 (x, 0)).2) ∧
    (∀ x ∈ Icc 0 (start p n), ∃ t ∈ Icc (start p n) (start p n + 1),
      dist ((stage p (n + 1)).1 (t, 0)) ((stage p n).1 (x, 0)) < accuracy n) :=
  (oneArch _ (stage p n).2 _ (start_nonneg p n) _ (accuracy_pos n)).choose_spec.2

private theorem stage_stable (p : ℕ) {n m : ℕ} (hnm : n ≤ m) {x : ℝ}
    (hx : x ≤ start p n) : (stage p m).1 (x, 0) = (stage p n).1 (x, 0) := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [(stage_step p m).1 x (Or.inl (hx.trans (start_mono p hnm))), ih]

private def curve (p : ℕ) (x : ℝ) : Plane := (stage p ⌈x⌉₊).1 (x, 0)

private theorem curve_eq_stage (p n : ℕ) {x : ℝ} (hx : x ≤ start p n) :
    curve p x = (stage p n).1 (x, 0) := by
  have hceil : x ≤ start p ⌈x⌉₊ := (Nat.le_ceil x).trans (le_start _ _)
  exact (stage_stable p (le_max_left ⌈x⌉₊ n) hceil).symm.trans
    (stage_stable p (le_max_right ⌈x⌉₊ n) hx)

private theorem continuous_curve (p : ℕ) : Continuous (curve p) := by
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hxn : x < start p n := hn.trans_le (le_start p n)
  have h : Continuous (fun y : ℝ => (stage p n).1 (y, (0 : ℝ))) :=
    (stage p n).2.1.comp (continuous_id.prodMk continuous_const)
  apply h.continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hxn] with y hy
  exact curve_eq_stage p n hy.le

private theorem injective_curve (p : ℕ) : Function.Injective (curve p) := by
  intro x y hxy
  let n := max ⌈x⌉₊ ⌈y⌉₊
  have hx : x ≤ start p n :=
    (Nat.le_ceil x).trans ((le_start p _).trans (start_mono p (le_max_left _ _)))
  have hy : y ≤ start p n :=
    (Nat.le_ceil y).trans ((le_start p _).trans (start_mono p (le_max_right _ _)))
  rw [curve_eq_stage p n hx, curve_eq_stage p n hy] at hxy
  exact congrArg Prod.fst ((stage p n).2.2.1 hxy)

private def axis (x : ℝ) : Plane := (x, 0)

private theorem curve_flat (p : ℕ) {x : ℝ}
    (hx : ∀ n, x ∉ Ioo (start p n) (start p n + 1)) : curve p x = axis x := by
  suffices h : ∀ n, (stage p n).1 (x, 0) = axis x from h ⌈x⌉₊
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hout : x ≤ start p n ∨ start p n + 1 ≤ x := by
      simpa only [mem_Ioo, not_and_or, not_lt] using hx n
    rw [(stage_step p n).1 x hout, ih]

private theorem curve_positive (p n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (start p n) (start p n + 1)) : 0 < (curve p x).2 := by
  have hbound : x ≤ start p (n + 1) := by
    rw [start_succ]
    exact hx.2.le.trans (by linarith)
  rw [curve_eq_stage p (n + 1) hbound]
  exact (stage_step p n).2.1 x hx.1 hx.2

private theorem curve_nonneg (p : ℕ) (x : ℝ) : 0 ≤ (curve p x).2 := by
  by_cases h : ∃ n, x ∈ Ioo (start p n) (start p n + 1)
  · obtain ⟨n, hn⟩ := h
    exact (curve_positive p n hn).le
  · rw [curve_flat p (fun n hn => h ⟨n, hn⟩)]
    exact le_rfl

private theorem curve_flat_of_nonpos (p : ℕ) {x : ℝ} (hx : (curve p x).2 ≤ 0) :
    curve p x = axis x :=
  curve_flat p (fun n hn => (not_lt_of_ge hx) (curve_positive p n hn))

private theorem archApart (n m : ℕ) :
    start 0 n + 1 ≤ start 1 m ∨ start 1 m + 1 ≤ start 0 n := by
  by_cases h : n ≤ m
  · have h' : (n : ℝ) ≤ m := by exact_mod_cast h
    left
    simp [start]
    linarith
  · have hm : m + 1 ≤ n := by omega
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    right
    simp [start]
    linarith

private theorem odd_flat_of_even {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc (start 0 n) (start 0 n + 1)) : curve 1 x = axis x := by
  apply curve_flat
  intro m hm
  rcases archApart n m with h | h
  · exact (not_lt_of_ge (hx.2.trans h)) hm.1
  · exact (not_lt_of_ge (h.trans hx.1)) hm.2

private theorem even_flat_of_odd {m : ℕ} {x : ℝ}
    (hx : x ∈ Icc (start 1 m) (start 1 m + 1)) : curve 0 x = axis x := by
  apply curve_flat
  intro n hn
  rcases archApart n m with h | h
  · exact (not_lt_of_ge (h.trans hx.1)) hn.2
  · exact (not_lt_of_ge (hx.2.trans h)) hn.1

private def offset : Bool → ℕ
  | false => 0
  | true => 1

private def reflect : Bool → Plane → Plane
  | false, z => z
  | true, z => (z.1, -z.2)

private theorem reflect_twice (b : Bool) (z : Plane) : reflect b (reflect b z) = z := by
  cases b <;> simp [reflect]

private theorem continuous_reflect (b : Bool) : Continuous (reflect b) := by
  cases b
  · exact continuous_id
  · exact continuous_fst.prodMk continuous_snd.neg

private def sideCurve (b : Bool) (x : ℝ) : Plane := reflect b (curve (offset b) x)

private theorem continuous_sideCurve (b : Bool) : Continuous (sideCurve b) :=
  (continuous_reflect b).comp (continuous_curve (offset b))

private theorem injective_sideCurve (b : Bool) : Function.Injective (sideCurve b) := by
  intro x y h
  apply injective_curve (offset b)
  have he := congrArg (reflect b) h
  simpa only [sideCurve, reflect_twice] using he

private theorem sideCurve_nonneg (b : Bool) (x : ℝ) :
    0 ≤ (reflect b (sideCurve b x)).2 := by
  simpa only [sideCurve, reflect_twice] using curve_nonneg (offset b) x

private def stitched (x : ℝ) : Plane := sideCurve false x + sideCurve true x - axis x

private theorem stitched_even {x : ℝ} (h : curve 1 x = axis x) :
    stitched x = sideCurve false x := by
  have hc : sideCurve true x = axis x := by
    change reflect true (curve 1 x) = axis x
    rw [h]
    simp [reflect, axis]
  simp [stitched, hc]

private theorem stitched_odd {x : ℝ} (h : curve 0 x = axis x) :
    stitched x = sideCurve true x := by
  have hc : sideCurve false x = axis x := h
  simp [stitched, hc]

private theorem stitched_on_arch (b : Bool) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (start (offset b) n) (start (offset b) n + 1)) :
    stitched x = sideCurve b x := by
  cases b
  · exact stitched_even (odd_flat_of_even hx)
  · exact stitched_odd (even_flat_of_odd hx)

private theorem stitched_eq_side (b : Bool) {x : ℝ} (h : 0 ≤ (reflect b (stitched x)).2) :
    stitched x = sideCurve b x := by
  by_cases hE : ∃ n, x ∈ Ioo (start 0 n) (start 0 n + 1)
  · obtain ⟨n, hn⟩ := hE
    have he := stitched_even (odd_flat_of_even ⟨hn.1.le, hn.2.le⟩)
    cases b
    · exact he
    · rw [he] at h
      have hle : (curve 0 x).2 ≤ 0 := by simpa [reflect, sideCurve, offset] using h
      exact stitched_odd (curve_flat_of_nonpos 0 hle)
  · have ho := stitched_odd (curve_flat 0 (fun n hn => hE ⟨n, hn⟩))
    cases b
    · rw [ho] at h
      have hle : (curve 1 x).2 ≤ 0 := by simpa [reflect, sideCurve, offset] using h
      exact stitched_even (curve_flat_of_nonpos 1 hle)
    · exact ho

private theorem continuous_stitched : Continuous stitched :=
  ((continuous_sideCurve false).add (continuous_sideCurve true)).sub
    (continuous_id.prodMk continuous_const)

private theorem injective_stitched : Function.Injective stitched := by
  intro x y he
  have step (b : Bool) (hx : 0 ≤ (reflect b (stitched x)).2) : x = y := by
    have hy : 0 ≤ (reflect b (stitched y)).2 := he ▸ hx
    apply injective_sideCurve b
    exact (stitched_eq_side b hx).symm.trans (he.trans (stitched_eq_side b hy))
  rcases le_total 0 (stitched x).2 with h | h
  · exact step false h
  · exact step true (neg_nonneg.mpr h)

private def ray : HalfLine → Plane := stitched ∘ Subtype.val

private theorem continuous_ray : Continuous ray := continuous_stitched.comp continuous_subtype_val

private theorem injective_ray : Function.Injective ray :=
  injective_stitched.comp Subtype.val_injective

private theorem curve_near (p : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Icc (start p n) (start p n + 1)) ∧
      Tendsto (fun n => curve p (u n)) atTop (𝓝 (curve p x)) := by
  have hstep (n : ℕ) :
      ∃ t ∈ Icc (start p n) (start p n + 1), x ≤ start p n →
        dist (curve p t) (curve p x) < accuracy n := by
    by_cases hxn : x ≤ start p n
    · obtain ⟨t, ht, hd⟩ := (stage_step p n).2.2 x ⟨hx, hxn⟩
      refine ⟨t, ht, fun _ => ?_⟩
      have htn : t ≤ start p (n + 1) := by
        rw [start_succ]
        exact ht.2.trans (by linarith)
      rwa [curve_eq_stage p (n + 1) htn, curve_eq_stage p n hxn]
    · exact ⟨start p n, ⟨le_rfl, by linarith⟩, fun h => (hxn h).elim⟩
  choose u hu hd using hstep
  refine ⟨u, hu, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  have hacc : Tendsto accuracy atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hacc.eventually (gt_mem_nhds hε))
  obtain ⟨N, hN⟩ := exists_nat_gt x
  refine ⟨max M N, fun n hn => ?_⟩
  have hNn : N ≤ n := (le_max_right M N).trans hn
  have hxn : x ≤ start p n :=
    hN.le.trans ((Nat.cast_le.mpr hNn).trans (le_start p n))
  exact (hd n hxn).trans (hM n ((le_max_left M N).trans hn))

private def archTimes (b : Bool) (n : ℕ) : Set HalfLine :=
  Icc ⟨start (offset b) n, start_nonneg _ _⟩
      ⟨start (offset b) n + 1, add_nonneg (start_nonneg _ _) zero_le_one⟩

private theorem archTimes_connected (b : Bool) (n : ℕ) : IsConnected (archTimes b n) := by
  let a := start (offset b) n
  let clamp (t : ℝ) : HalfLine := ⟨max 0 t, le_max_left (0 : ℝ) t⟩
  have hc : Continuous clamp := (continuous_const.max continuous_id).subtype_mk _
  have himage : clamp '' Icc a (a + 1) = archTimes b n := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      change max 0 y ∈ Icc a (a + 1)
      rwa [max_eq_right ((start_nonneg _ _).trans hy.1)]
    · intro ht
      exact ⟨t, ht, Subtype.ext (max_eq_right t.2)⟩
  rw [← himage]
  exact (isConnected_Icc (show a ≤ a + 1 by linarith)).image clamp hc.continuousOn

private theorem ray_near (b : Bool) (x : HalfLine) :
    ∃ u : ℕ → HalfLine, (∀ n, u n ∈ archTimes b n) ∧
      Tendsto u atTop atTop ∧ Tendsto (fun n => ray (u n)) atTop (𝓝 (sideCurve b x)) := by
  obtain ⟨u, hu, hulim⟩ := curve_near (offset b) x x.2
  let a (n : ℕ) : HalfLine := ⟨u n, (start_nonneg _ _).trans (hu n).1⟩
  refine ⟨a, hu, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro y
    obtain ⟨N, hN⟩ := exists_nat_gt (y : ℝ)
    filter_upwards [eventually_ge_atTop N] with n hn
    change (y : ℝ) ≤ u n
    exact hN.le.trans ((Nat.cast_le.mpr hn).trans ((le_start _ n).trans (hu n).1))
  · have h := ((continuous_reflect b).tendsto (curve (offset b) x)).comp hulim
    exact h.congr (fun n => (stitched_on_arch b n (hu n)).symm)

private theorem ray_limits : LimitsOntoItself ray := by
  rintro z ⟨x, rfl⟩
  have step (b : Bool) (h : 0 ≤ (reflect b (ray x)).2) :
      ∃ u : ℕ → HalfLine, Tendsto u atTop atTop ∧
        Tendsto (fun n => ray (u n)) atTop (𝓝 (ray x)) := by
    obtain ⟨u, _, hu, hulim⟩ := ray_near b x
    refine ⟨u, hu, ?_⟩
    have he : ray x = sideCurve b x := stitched_eq_side b h
    rwa [he]
  rcases le_total 0 (ray x).2 with h | h
  · exact step false h
  · exact step true (neg_nonneg.mpr h)

private theorem connected_of_arcs {X : Type*} [TopologicalSpace X] (A : Set X)
    (C : ℕ → Set X) (hC : ∀ n, IsConnected (C n)) (hsub : ∀ n, C n ⊆ A)
    (hnear : ∀ x ∈ A, ∃ u : ℕ → X,
      (∀ n, u n ∈ C n) ∧ Tendsto u atTop (𝓝 x)) : IsConnected A := by
  refine ⟨(hC 0).nonempty.mono (hsub 0), ?_⟩
  intro U V hU hV hcover hx hy
  obtain ⟨x, hxA, hxU⟩ := hx
  obtain ⟨y, hyA, hyV⟩ := hy
  obtain ⟨u, hu, hulim⟩ := hnear x hxA
  obtain ⟨v, hv, hvlim⟩ := hnear y hyA
  have heU := hulim.eventually (hU.mem_nhds hxU)
  have heV := hvlim.eventually (hV.mem_nhds hyV)
  obtain ⟨n, hnU, hnV⟩ := (heU.and heV).exists
  exact ((hC n).isPreconnected U V hU hV ((hsub n).trans hcover)
    ⟨u n, hu n, hnU⟩ ⟨v n, hv n, hnV⟩).mono (by
      intro z hz
      exact ⟨hsub n hz.1, hz.2⟩)

private def piece (b : Bool) : Set ↥(range ray) :=
  {z | 0 ≤ (reflect b z.1).2}

private theorem piece_closed (b : Bool) : IsClosed (piece b) :=
  isClosed_le continuous_const ((continuous_reflect b).comp continuous_subtype_val).snd

private theorem piece_connected (b : Bool) : IsConnected (piece b) := by
  let r := rangeFactorization ray
  let C (n : ℕ) := r '' archTimes b n
  apply connected_of_arcs (piece b) C
  · intro n
    exact (archTimes_connected b n).image r continuous_ray.rangeFactorization.continuousOn
  · intro n z hz
    obtain ⟨t, ht, rfl⟩ := hz
    change 0 ≤ (reflect b (stitched (t : ℝ))).2
    rw [stitched_on_arch b n ht]
    exact sideCurve_nonneg b t
  · intro z hz
    obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
    obtain ⟨u, hu, _, hulim⟩ := ray_near b x
    refine ⟨fun n => r (u n), fun n => ⟨u n, hu n, rfl⟩, tendsto_subtype_rng.2 ?_⟩
    change Tendsto (fun n => ray (u n)) atTop (𝓝 (ray x))
    have he : ray x = sideCurve b x := stitched_eq_side b hz
    rwa [he]

private theorem piece_proper (b : Bool) : piece b ≠ univ := by
  let a := start (offset (!b)) 0
  let t : HalfLine := ⟨a + 1 / 2, show 0 ≤ a + 1 / 2 from by
    linarith [start_nonneg (offset (!b)) 0]⟩
  have ht : (t : ℝ) ∈ Ioo a (a + 1) := by
    change a < a + 1 / 2 ∧ a + 1 / 2 < a + 1
    constructor <;> linarith
  have hpos := curve_positive (offset (!b)) 0 ht
  have he := stitched_on_arch (!b) 0 (x := t) ⟨ht.1.le, ht.2.le⟩
  intro hall
  have hm : rangeFactorization ray t ∈ piece b := by
    rw [hall]
    exact mem_univ _
  change 0 ≤ (reflect b (stitched (t : ℝ))).2 at hm
  rw [he] at hm
  cases b <;> simp [sideCurve, reflect, offset] at hm hpos <;> linarith

private theorem piece_cover : piece false ∪ piece true = univ := by
  apply eq_univ_of_forall
  intro z
  rcases le_total 0 z.1.2 with hz | hz
  · exact Or.inl hz
  · exact Or.inr (neg_nonneg.mpr hz)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418244.main) := by
  intro h
  have hi := h ray continuous_ray injective_ray ray_limits
  exact hi.2 ⟨piece false, piece true, piece_proper false, piece_proper true,
    piece_closed false, piece_closed true, piece_connected false, piece_connected true,
    piece_cover⟩
