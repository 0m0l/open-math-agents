import OMAStatements.S_mo_247198

open Set Function Topology Filter Metric
open scoped unitInterval

namespace OMA.Mo247198

private def HasLog {X : Type*} [TopologicalSpace X] (f : X → ℂ) : Prop :=
  ∃ g : C(X, ℂ), ∀ x, Complex.exp (g x) = f x

private theorem log_of_simplyConnected {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (f : C(X, ℂ))
    (hf : ∀ x, f x ≠ 0) (x₀ : X) : HasLog f := by
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (a₀ := x₀) (Complex.exp_log (hf x₀)) (fun x => by simpa using hf x)
  exact ⟨g, congrFun hg⟩

private theorem log_at_end {X : Type*} [TopologicalSpace X] (H : C(unitInterval × X, ℂ))
    (hn : ∀ p, H p ≠ 0) (h : HasLog (fun x => H (0, x))) :
    HasLog (fun x => H (1, x)) := by
  obtain ⟨g, hg⟩ := h
  let H' : C(unitInterval × X, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨H p, hn p⟩, H.continuous.subtype_mk _⟩
  have h₀ : ∀ x, H' (0, x) = ⟨Complex.exp (g x), Complex.exp_ne_zero _⟩ :=
    fun x => Subtype.ext (hg x).symm
  let G := Complex.isCoveringMap_exp.liftHomotopy H' g h₀
  refine ⟨⟨fun x => G (1, x), G.continuous.comp (by fun_prop)⟩, fun x => ?_⟩
  exact congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H' g h₀) (1, x))

private noncomputable abbrev period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem period_ne_zero : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem exp_fiber_constant {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {d : X → ℂ} (hd : ContinuousOn d s)
    (hexp : ∀ x ∈ s, Complex.exp (d x) = 1) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    d x = d y := by
  have hcount : (range fun n : ℤ => (n : ℂ) * period).Countable := countable_range _
  apply hcount.isTotallyDisconnected (d '' s) _ (hs.image d hd)
    (mem_image_of_mem d hx) (mem_image_of_mem d hy)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexp z hz)
  exact ⟨n, hn.symm⟩

private theorem circle_power_no_log {n : ℤ} (hn : n ≠ 0) :
    ¬ HasLog (fun z : Circle => (z : ℂ) ^ n) := by
  rintro ⟨g, hg⟩
  let d : ℝ → ℂ := fun x => g (Circle.exp x) - (n : ℂ) * ((x : ℂ) * Complex.I)
  have hd : Continuous d := by
    dsimp [d]
    exact (g.continuous.comp Circle.exp.continuous).sub (by fun_prop)
  have hd₁ : ∀ x : ℝ, Complex.exp (d x) = 1 := by
    intro x
    simp only [d, Complex.exp_sub, hg, Circle.coe_exp, Complex.exp_int_mul]
    exact div_self (zpow_ne_zero _ (Complex.exp_ne_zero _))
  have hh := exp_fiber_constant (s := (univ : Set ℝ)) isPreconnected_univ
    hd.continuousOn (fun x _ => hd₁ x) (mem_univ (2 * Real.pi)) (mem_univ 0)
  have hz : (n : ℂ) * period = 0 := by
    simpa [d, period] using hh
  exact (mul_ne_zero (Int.cast_ne_zero.mpr hn) period_ne_zero) hz

private theorem circle_log_and_power (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) :
    ∃ (n : ℤ) (g : C(Circle, ℂ)), ∀ z, Complex.exp (g z) * (z : ℂ) ^ n = f z := by
  obtain ⟨l, hl⟩ := log_of_simplyConnected
    (f.comp ⟨Circle.exp, Circle.exp.continuous⟩) (fun x => hf (Circle.exp x)) 0
  change ∀ x, Complex.exp (l x) = f (Circle.exp x) at hl
  let d : ℝ → ℂ := fun x => l (x + 2 * Real.pi) - l x
  have hd : Continuous d := by
    dsimp [d]
    exact (l.continuous.comp (by fun_prop)).sub l.continuous
  have hd₁ : ∀ x, Complex.exp (d x) = 1 := by
    intro x
    change Complex.exp (l (x + 2 * Real.pi) - l x) = 1
    rw [Complex.exp_sub, hl, hl, Circle.periodic_exp x]
    exact div_self (hf _)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hd₁ 0)
  let k : ℝ → ℂ := fun x => l x - (n : ℂ) * ((x : ℂ) * Complex.I)
  have hk : Continuous k := l.continuous.sub (by fun_prop)
  have hkp : Function.Periodic k (2 * Real.pi) := by
    intro x
    have hh := exp_fiber_constant (s := (univ : Set ℝ)) isPreconnected_univ
      hd.continuousOn (fun x _ => hd₁ x) (mem_univ x) (mem_univ 0)
    have hstep : l (x + 2 * Real.pi) - l x = (n : ℂ) * period := hh.trans hn
    simp only [k, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination hstep
  let g : Circle → ℂ := hkp.lift ∘ AddCircle.homeomorphCircle'.symm
  have hg (x : ℝ) : g (Circle.exp x) = k x := by
    have hcircle : AddCircle.homeomorphCircle'.symm (Circle.exp x) =
        (x : AddCircle (2 * Real.pi)) := by
      apply AddCircle.homeomorphCircle'.injective
      simp only [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
    simpa only [g, comp_apply, hcircle] using hkp.lift_coe x
  refine ⟨n, ⟨g, (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.mpr ?_⟩, ?_⟩
  · change Continuous (fun x => g (Circle.exp x))
    simpa only [hg] using hk
  · rintro z
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    change Complex.exp (g (Circle.exp x)) * _ = _
    rw [hg, Circle.coe_exp, ← Complex.exp_int_mul]
    simp only [k, ← Complex.exp_add, sub_add_cancel, hl]

private theorem log_close {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ x, f x ≠ 0)
    (hclose : ∀ x, ‖g x - f x‖ < ‖f x‖) :
    (∀ x, g x ≠ 0) ∧ (HasLog g ↔ HasLog f) := by
  have hg₀ (x : X) : g x ≠ 0 := by
    intro h
    simpa [h] using hclose x
  let r : X → ℂ := fun x => g x / f x
  have hr (x : X) : r x ∈ Complex.slitPlane := by
    have h : ‖r x - 1‖ < 1 := by
      rw [show r x - 1 = (g x - f x) / f x by dsimp [r]; field_simp [hn x], norm_div]
      exact (div_lt_iff₀ (norm_pos_iff.mpr (hn x))).mpr (by simpa using hclose x)
    have hr' := (Complex.abs_re_le_norm (r x - 1)).trans_lt h
    rw [Complex.sub_re, Complex.one_re] at hr'
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp hr').1]))
  let l : C(X, ℂ) := ⟨fun x => Complex.log (r x), (hg.div hf hn).clog hr⟩
  have hl (x : X) : Complex.exp (l x) = g x / f x :=
    Complex.exp_log (div_ne_zero (hg₀ x) (hn x))
  refine ⟨hg₀, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    refine ⟨k - l, fun x => ?_⟩
    change Complex.exp (k x - l x) = f x
    rw [Complex.exp_sub, hk, hl]
    field_simp [hn x, hg₀ x]
  · rintro ⟨k, hk⟩
    refine ⟨l + k, fun x => ?_⟩
    change Complex.exp (l x + k x) = g x
    rw [Complex.exp_add, hl, hk, div_mul_cancel₀ _ (hn x)]

private theorem isOpen_log_status {X : Type*} [TopologicalSpace X]
    {F : X × Circle → ℂ} (hF : Continuous F) (b : Prop) :
    IsOpen {x | (∀ z, F (x, z) ≠ 0) ∧ (HasLog (fun z => F (x, z)) ↔ b)} := by
  refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
  have ha₀ : ∀ z : Circle, F (a, z) ≠ 0 := ha.1
  let V : Set (X × Circle) := {p | ‖F p - F (a, p.2)‖ < ‖F (a, p.2)‖}
  have hround : Continuous (fun p : X × Circle => F (a, p.2)) := hF.comp (by fun_prop)
  have hV : IsOpen V := isOpen_lt (hF.sub hround).norm hround.norm
  obtain ⟨U, W, hU, _, haU, hW, hUW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := a)) (isCompact_univ (X := Circle)) hV (by
      rintro ⟨x, z⟩ ⟨hx, _⟩
      have : x = a := mem_singleton_iff.mp hx
      subst x
      simpa [V] using norm_pos_iff.mpr (ha₀ z))
  refine Filter.mem_of_superset (hU.mem_nhds (haU (by simp))) fun x hx => ?_
  have hclose := log_close (hF.comp (by fun_prop : Continuous (fun z => (a, z))))
    (hF.comp (by fun_prop : Continuous (fun z => (x, z)))) ha₀
    (fun z => hUW ⟨hx, hW (mem_univ z)⟩)
  exact ⟨hclose.1, hclose.2.trans ha.2⟩

private theorem component_frontier {C : Set ℂ} (hC : IsClosed C) (x : ℂ) :
    frontier (connectedComponentIn Cᶜ x) ⊆ C := by
  let U := connectedComponentIn Cᶜ x
  have hU : IsOpen U := hC.isOpen_compl.connectedComponentIn
  intro z hz
  change z ∈ frontier U at hz
  have hz' : z ∈ closure U ∧ z ∉ U := by
    simpa only [frontier, hU.interior_eq, Set.mem_sdiff] using hz
  by_contra hzc
  let V := connectedComponentIn Cᶜ z
  have hV : IsOpen V := hC.isOpen_compl.connectedComponentIn
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.mp hz'.1 V
    (hV.mem_nhds (mem_connectedComponentIn hzc))
  have hUV : V = U := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyU).symm
  exact hz'.2 (hUV ▸ mem_connectedComponentIn hzc)

/-- A nonzero power of the radial map cannot be extended across a bounded hole. -/
private theorem bounded_obstruction {γ : Circle → ℂ} (hγ : Continuous γ)
    {x : ℂ} (hx : x ∈ (range γ)ᶜ)
    (hb : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ x))
    {n : ℤ} (hn : n ≠ 0) (g : C(ℂ, ℂ)) (B : ℂ → ℂ)
    (hB : ContinuousOn B (closure (connectedComponentIn (range γ)ᶜ x)))
    (hBn : ∀ z ∈ connectedComponentIn (range γ)ᶜ x, B z ≠ 0)
    (heq : ∀ z, Complex.exp (g (γ z)) * B (γ z) = (γ z - x) ^ n) : False := by
  classical
  let U := connectedComponentIn (range γ)ᶜ x
  have hC : IsClosed (range γ) := (isCompact_range hγ).isClosed
  have hU : IsOpen U := hC.isOpen_compl.connectedComponentIn
  have hxU : x ∈ U := mem_connectedComponentIn hx
  let p : ℂ → ℂ := fun z => Complex.exp (g z) * B z
  let q : ℂ → ℂ := fun z => (z - x) ^ n
  let f := U.piecewise p q
  have hq : ContinuousOn q (closure Uᶜ) := by
    rw [hU.isClosed_compl.closure_eq]
    exact (continuousOn_zpow₀ n).comp (by fun_prop)
      (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hxU hz).symm)
  have hf : Continuous f := continuous_piecewise (fun z hz => by
      obtain ⟨w, rfl⟩ := component_frontier hC x hz
      exact heq w) ((Complex.continuous_exp.comp g.continuous).continuousOn.mul hB) hq
  have hf₀ (z : ℂ) : f z ≠ 0 := by
    by_cases hz : z ∈ U
    · change U.piecewise p q z ≠ 0
      rw [piecewise_eq_of_mem U p q hz]
      exact mul_ne_zero (Complex.exp_ne_zero _) (hBn z hz)
    · change U.piecewise p q z ≠ 0
      rw [piecewise_eq_of_notMem U p q hz]
      exact zpow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hxU hz).symm)
  obtain ⟨logF, hlogF⟩ := log_of_simplyConnected ⟨f, hf⟩ hf₀ 0
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall x).mp hb
  let r := max R 0 + 1
  have hr₀ : 0 < r := add_pos_of_nonneg_of_pos (le_max_right R 0) zero_lt_one
  have hrR : R < r := (le_max_left R 0).trans_lt (lt_add_one _)
  let c : Circle → ℂ := fun z => x + (r : ℂ) * (z : ℂ)
  let k : ℂ := (r : ℂ) ^ n
  have hk : k ≠ 0 := zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr₀.ne')
  apply circle_power_no_log hn
  refine ⟨⟨fun z => logF (c z) - Complex.log k,
      (logF.continuous.comp (by dsimp [c]; fun_prop)).sub continuous_const⟩, fun z => ?_⟩
  have hcz : c z ∉ U := by
    intro hz
    have h := hR hz
    rw [mem_closedBall, dist_eq_norm] at h
    have he : ‖c z - x‖ = r := by
      simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀, Circle.norm_coe]
    exact hrR.not_ge (he ▸ h)
  have he : c z - x = (r : ℂ) * z := add_sub_cancel_left _ _
  change Complex.exp (logF (c z) - Complex.log k) = _
  have hlogFc : Complex.exp (logF (c z)) = U.piecewise p q (c z) := hlogF (c z)
  rw [Complex.exp_sub, Complex.exp_log hk, hlogFc, piecewise_eq_of_notMem U p q hcz]
  change (c z - x) ^ n / k = _
  rw [he, mul_zpow]
  exact mul_div_cancel_left₀ _ hk

private theorem log_at_far_point {γ : Circle → ℂ} (hγ : Continuous γ)
    {x : ℂ} (hx : ∀ z, ‖γ z‖ < ‖x‖) : HasLog (fun z => γ z - x) := by
  have hx₀ : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg (γ 1)).trans_lt (hx 1))
  apply (log_close (f := fun _ => -x) continuous_const
    (hγ.sub continuous_const) (fun _ => neg_ne_zero.mpr hx₀)
    (by simpa using hx)).2.mpr
  exact ⟨ContinuousMap.const _ (Complex.log (-x)), fun _ => Complex.exp_log (neg_ne_zero.mpr hx₀)⟩

private theorem bounded_iff_no_log {γ : Circle → ℂ} (hγ : Continuous γ)
    (hi : Injective γ) {x : ℂ} (hx : x ∈ (range γ)ᶜ) :
    Bornology.IsBounded (connectedComponentIn (range γ)ᶜ x) ↔
      ¬ HasLog (fun z => γ z - x) := by
  constructor
  · rintro hb ⟨l, hl⟩
    obtain ⟨g, hg⟩ := l.exists_extension (hγ.isClosedEmbedding hi)
    have hgr (z : Circle) : g (γ z) = l z := DFunLike.congr_fun hg z
    exact bounded_obstruction hγ hx hb (n := 1) one_ne_zero g (fun _ => 1)
      continuousOn_const (fun _ _ => one_ne_zero) (fun z => by simp [hgr, hl])
  · intro h
    by_contra hb
    let S := connectedComponentIn (range γ)ᶜ x
    let F : ℂ × Circle → ℂ := fun p => γ p.2 - p.1
    let P := {y : ℂ | (∀ z, F (y, z) ≠ 0) ∧ (HasLog (fun z => F (y, z)) ↔ True)}
    let Q := {y : ℂ | (∀ z, F (y, z) ≠ 0) ∧ (HasLog (fun z => F (y, z)) ↔ False)}
    have hF : Continuous F := (hγ.comp continuous_snd).sub continuous_fst
    have hP : IsOpen P := isOpen_log_status hF True
    have hQ : IsOpen Q := isOpen_log_status hF False
    have hd : Disjoint P Q := disjoint_left.2 fun y hy hy' => hy'.2.mp (hy.2.mpr trivial)
    have hc : S ⊆ P ∪ Q := by
      intro y hy
      have hy' : y ∉ range γ := connectedComponentIn_subset _ _ hy
      have hn (z : Circle) : F (y, z) ≠ 0 :=
        sub_ne_zero.mpr (fun he => hy' ⟨z, he⟩)
      by_cases hL : HasLog (fun z => F (y, z))
      · exact Or.inl ⟨hn, by simp [hL]⟩
      · exact Or.inr ⟨hn, by simp [hL]⟩
    obtain ⟨R, hR⟩ := (isCompact_range hγ).isBounded.exists_norm_le
    obtain ⟨y, hyS, hyR⟩ : ∃ y ∈ S, R < ‖y‖ := by
      by_contra! hR'
      exact hb (isBounded_iff_forall_norm_le.mpr ⟨R, hR'⟩)
    have hyγ (z : Circle) : ‖γ z‖ < ‖y‖ := (hR _ (mem_range_self z)).trans_lt hyR
    have hy : y ∈ P := ⟨fun z => sub_ne_zero.mpr (fun he => (hyγ z).ne (congrArg norm he)),
      iff_true_intro (log_at_far_point hγ hyγ)⟩
    have hSP := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hP hQ hd hc ⟨y, hyS, hy⟩
    exact h ((hSP (mem_connectedComponentIn hx)).2.mpr trivial)

private theorem bounded_components_eq {γ : Circle → ℂ} (hγ : Continuous γ)
    (hi : Injective γ) {x y : ℂ} (hx : x ∈ (range γ)ᶜ) (hy : y ∈ (range γ)ᶜ)
    (hbx : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ x))
    (hby : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ y)) :
    connectedComponentIn (range γ)ᶜ x = connectedComponentIn (range γ)ᶜ y := by
  by_contra hne
  let U := connectedComponentIn (range γ)ᶜ x
  have hC : IsClosed (range γ) := (isCompact_range hγ).isClosed
  have hU : IsOpen U := hC.isOpen_compl.connectedComponentIn
  have hycl : y ∉ closure U := fun hycl =>
    hy (component_frontier hC x (by
      rw [frontier, hU.interior_eq]
      exact ⟨hycl, fun hyU => hne (connectedComponentIn_eq hyU)⟩))
  obtain ⟨n, lx, hlx⟩ := circle_log_and_power ⟨fun z => γ z - x, hγ.sub continuous_const⟩
    (fun z => sub_ne_zero.mpr (fun he => hx ⟨z, he⟩))
  obtain ⟨m, ly, hly⟩ := circle_log_and_power ⟨fun z => γ z - y, hγ.sub continuous_const⟩
    (fun z => sub_ne_zero.mpr (fun he => hy ⟨z, he⟩))
  have hm : m ≠ 0 := by
    rintro rfl
    exact (bounded_iff_no_log hγ hi hy).mp hby ⟨ly, fun z => by simpa using hly z⟩
  let l : C(Circle, ℂ) := ⟨fun z => (m : ℂ) * lx z - (n : ℂ) * ly z, by fun_prop⟩
  obtain ⟨g, hg⟩ := l.exists_extension (hγ.isClosedEmbedding hi)
  have hgr (z : Circle) : g (γ z) = (m : ℂ) * lx z - (n : ℂ) * ly z :=
    DFunLike.congr_fun hg z
  apply bounded_obstruction hγ hx hbx hm g (fun z => (z - y) ^ n)
  · exact (continuousOn_zpow₀ n).comp (by fun_prop)
      (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hycl))
  · exact fun z hz => zpow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem (subset_closure hz) hycl))
  · intro z
    have ex : Complex.exp (lx z) * (z : ℂ) ^ n = γ z - x := hlx z
    have ey : Complex.exp (ly z) * (z : ℂ) ^ m = γ z - y := hly z
    rw [hgr, Complex.exp_sub, Complex.exp_int_mul, Complex.exp_int_mul, ← ey, ← ex,
      mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm m n]
    field_simp [Complex.exp_ne_zero]

/-- Doyle's line-separation argument, using logarithms on the two vertical
    half spaces (Plane separation, doi:10.1017/S0305004100042821). -/
private theorem closed_line_separates (γ : ℝ → ℂ) (hγ : Continuous γ)
    (F : C(ℂ, ℝ)) (hF : ∀ r, F (γ r) = r) (hzero : (0 : ℂ) ∉ range γ) :
    ¬ IsPreconnected (range γ)ᶜ := by
  classical
  intro hpc
  let f : ℂ × ℝ → ℂ := fun p => p.1 - γ (p.2 + F p.1)
  have hf : Continuous f := continuous_fst.sub (hγ.comp
    (continuous_snd.add (F.continuous.comp continuous_fst)))
  have hzeros {p : ℂ × ℝ} (hp : f p = 0) : p.2 = 0 ∧ p.1 ∈ range γ := by
    have he : p.1 = γ (p.2 + F p.1) := sub_eq_zero.mp hp
    have hF' : F p.1 = p.2 + F p.1 := (congrArg F he).trans (hF _)
    exact ⟨by linarith, ⟨_, he.symm⟩⟩
  let D : Set (ℂ × ℝ) := {p | f p ≠ 0}
  let A (s : ℝ) : Set D := {p | 0 ≤ s * p.1.2}
  have hA (s : ℝ) : IsClosed (A s) := isClosed_le continuous_const
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
  have half_log (s : ℝ) (hs : s ≠ 0) :
      ∃ l : C(D, ℂ), ∀ p ∈ A s, Complex.exp (l p) = f p := by
    let z : A s → ℂ := fun p => p.1.1.1
    let r : A s → ℝ := fun p => p.1.1.2
    let H : C(unitInterval × A s, ℂ) :=
      ⟨fun p => f (z p.2, (1 - (p.1 : ℝ)) * s + (p.1 : ℝ) * r p.2),
        hf.comp (by dsimp [z, r]; fun_prop)⟩
    have hH (p : unitInterval × A s) : H p ≠ 0 := by
      obtain ⟨t, p⟩ := p
      by_cases ht : t = 1
      · subst t
        rw [show H (1, p) = f p.1.1 by simp [H, z, r]]
        exact p.1.2
      have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
      intro he
      have hz := (hzeros he).1
      change (1 - (t : ℝ)) * s + (t : ℝ) * r p = 0 at hz
      have hpos : 0 < s * ((1 - (t : ℝ)) * s + (t : ℝ) * r p) := by
        rw [show s * ((1 - (t : ℝ)) * s + (t : ℝ) * r p) =
          (1 - (t : ℝ)) * (s * s) + (t : ℝ) * (s * r p) by ring]
        exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (mul_self_pos.mpr hs))
          (mul_nonneg t.2.1 p.2)
      simp [hz] at hpos
    obtain ⟨l₀, hl₀⟩ := log_of_simplyConnected
      ⟨fun w => f (w, s), hf.comp (by fun_prop)⟩
      (fun w hw => hs (hzeros hw).1) 0
    have hStart : HasLog (fun p => H (0, p)) := by
      refine ⟨l₀.comp ⟨z, by dsimp [z]; fun_prop⟩, fun p => ?_⟩
      change Complex.exp (l₀ (z p)) = H (0, p)
      simpa [H] using hl₀ (z p)
    obtain ⟨l, hl⟩ := log_at_end H hH hStart
    obtain ⟨L, hL⟩ := l.exists_restrict_eq (hA s)
    refine ⟨L, fun p hp => ?_⟩
    have hLp : L p = l ⟨p, hp⟩ := DFunLike.congr_fun hL ⟨p, hp⟩
    rw [hLp]
    simpa [H, z, r] using hl ⟨p, hp⟩
  obtain ⟨u, hu⟩ := half_log 1 one_ne_zero
  obtain ⟨v, hv⟩ := half_log (-1) (by norm_num)
  let S : Set ℂ := (range γ)ᶜ
  let lift : S → D := fun x => ⟨(x, 0), fun h => x.2 (hzeros h).2⟩
  have hlift : Continuous lift := by dsimp [lift]; fun_prop
  let diff : S → ℂ := fun x => u (lift x) - v (lift x)
  have hdiff : Continuous diff := (u.continuous.comp hlift).sub (v.continuous.comp hlift)
  have hexp (x : S) : Complex.exp (diff x) = 1 := by
    change Complex.exp (u (lift x) - v (lift x)) = 1
    rw [Complex.exp_sub, hu (lift x) (by simp [A, lift]), hv (lift x) (by simp [A, lift])]
    exact div_self (lift x).2
  have hpre : IsPreconnected (univ : Set S) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    simpa only [image_univ, Subtype.range_val] using hpc
  let x₀ : S := ⟨0, hzero⟩
  let k := diff x₀
  have hk : Complex.exp k = 1 := hexp x₀
  let w : C(D, ℂ) := v + ContinuousMap.const _ k
  have hfront (p : D) (hp : p ∈ frontier (A 1)) : u p = w p := by
    have hA' : A 1 = (fun p : D => p.1.2) ⁻¹' Ici (0 : ℝ) := by
      ext x
      simp [A]
    have hh := (continuous_snd.comp
      (continuous_subtype_val : Continuous ((↑) : D → ℂ × ℝ))).frontier_preimage_subset (Ici 0)
    rw [hA'] at hp
    have hz : p.1.2 = 0 := by
      have h := hh hp
      rw [frontier_Ici] at h
      exact h
    have hx : p.1.1 ∉ range γ := by
      rintro ⟨t, ht⟩
      apply p.2
      obtain ⟨⟨a, b⟩, _⟩ := p
      change b = 0 at hz
      change γ t = a at ht
      subst b
      subst a
      simp [f, hF]
    let x : S := ⟨p.1.1, hx⟩
    have hpx : lift x = p := Subtype.ext (Prod.ext rfl hz.symm)
    have hd := exp_fiber_constant hpre hdiff.continuousOn (fun x _ => hexp x)
      (mem_univ x) (mem_univ x₀)
    change u (lift x) - v (lift x) = k at hd
    rw [hpx] at hd
    change u p = v p + k
    exact (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)
  let L : C(D, ℂ) := ⟨(A 1).piecewise u w, u.continuous.piecewise hfront w.continuous⟩
  have hL (p : D) : Complex.exp (L p) = f p := by
    change Complex.exp ((A 1).piecewise u w p) = _
    by_cases hp : p ∈ A 1
    · rw [piecewise_eq_of_mem (A 1) u w hp]
      exact hu p hp
    · rw [piecewise_eq_of_notMem (A 1) u w hp]
      have hp' : p ∈ A (-1) := by
        simp only [A, mem_ofPred_eq, one_mul, not_le] at hp
        simpa [A] using hp.le
      change Complex.exp (v p + k) = f p
      rw [Complex.exp_add, hv p hp', hk, mul_one]
  let base : Circle → ℂ × ℝ := fun z => (γ 0 + (z : ℂ), -F (γ 0 + (z : ℂ)))
  have hb (z : Circle) : f (base z) = z := by simp [f, base]
  let j : Circle → D := fun z => ⟨base z, by
    change f (base z) ≠ 0
    rw [hb]
    exact z.coe_ne_zero⟩
  have hj : Continuous j := by dsimp [j, base]; fun_prop
  exact circle_power_no_log (n := 1) one_ne_zero
    ⟨L.comp ⟨j, hj⟩, fun z => by
      change Complex.exp (L (j z)) = (z : ℂ) ^ (1 : ℤ)
      simpa only [zpow_one] using (hL (j z)).trans (hb z)⟩

private noncomputable def circleParam (r : ℝ) : Circle :=
  Circle.exp (2 * Real.arctan r)

private theorem circle_exp_pi : Circle.exp Real.pi = (-1 : Circle) := by
  apply Subtype.ext
  simpa only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one] using Complex.exp_pi_mul_I

private theorem circleParam_arg (r : ℝ) : ((circleParam r : Circle) : ℂ).arg = 2 * Real.arctan r :=
  Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan r])
    (by linarith [Real.arctan_lt_pi_div_two r])

private theorem circleParam_ne (r : ℝ) : circleParam r ≠ -1 := by
  intro he
  have he' := congrArg (fun z : Circle => (z : ℂ).arg) he
  rw [circleParam_arg] at he'
  have hm : ((-1 : Circle) : ℂ).arg = Real.pi := by simp [Complex.arg_neg_one]
  rw [hm] at he'
  linarith [Real.arctan_lt_pi_div_two r]

private theorem circle_arg_lt {z : Circle} (hz : z ≠ -1) : (z : ℂ).arg < Real.pi :=
  lt_of_le_of_ne (Complex.arg_le_pi _) (fun he => hz (by
    rw [← Circle.exp_arg z, he, circle_exp_pi]))

private theorem circleParam_surj {z : Circle} (hz : z ≠ -1) :
    ∃ r, circleParam r = z := by
  refine ⟨Real.tan ((z : ℂ).arg / 2), ?_⟩
  unfold circleParam
  rw [Real.arctan_tan (by linarith [Complex.neg_pi_lt_arg (z : ℂ)])
      (by linarith [circle_arg_lt hz]), show 2 * ((z : ℂ).arg / 2) = (z : ℂ).arg by ring]
  exact Circle.exp_arg z

/-- Inversion about a point on the curve carries the punctured curve
    to a closed copy of the line. -/
private theorem circle_separates (γ : Circle → ℂ) (hγ : Continuous γ) (hi : Injective γ) :
    ¬ IsPreconnected (range γ)ᶜ := by
  intro hp
  let p := γ (-1)
  let κ : ℝ → ℂ := fun r => (γ (circleParam r) - p)⁻¹
  have hne (r : ℝ) : γ (circleParam r) - p ≠ 0 :=
    sub_ne_zero.mpr (fun e => circleParam_ne r (hi e))
  have hc : Continuous circleParam := Circle.exp.continuous.comp
    (continuous_const.mul Real.continuous_arctan)
  have hκ : Continuous κ := ((hγ.comp hc).sub continuous_const).inv₀ hne
  have hκ₀ (r : ℝ) : κ r ≠ 0 := inv_ne_zero (hne r)
  have hzero : (0 : ℂ) ∉ range κ := by
    rintro ⟨r, hr⟩
    exact hκ₀ r hr
  have hrange (x : ℂ) : x ∈ range κ ↔ ∃ z : Circle, (γ z - p) * x = 1 := by
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨circleParam r, mul_inv_cancel₀ (hne r)⟩
    · rintro ⟨z, hz⟩
      have hz' : z ≠ -1 := by
        rintro rfl
        simp [p] at hz
      obtain ⟨r, rfl⟩ := circleParam_surj hz'
      refine ⟨r, ?_⟩
      change (γ (circleParam r) - p)⁻¹ = x
      calc
        _ = (γ (circleParam r) - p)⁻¹ * ((γ (circleParam r) - p) * x) := by rw [hz, mul_one]
        _ = x := by rw [← mul_assoc, inv_mul_cancel₀ (hne r), one_mul]
  have hclosed : IsClosed (range κ) := by
    let K : Set (Circle × ℂ) := {a | (γ a.1 - p) * a.2 = 1}
    have hK : IsClosed K := isClosed_eq ((hγ.comp continuous_fst).sub continuous_const |>.mul
      continuous_snd) continuous_const
    have hKK : Prod.snd '' K = range κ := by
      ext x
      rw [hrange]
      constructor
      · rintro ⟨⟨z, _⟩, hz, rfl⟩
        exact ⟨z, hz⟩
      · rintro ⟨z, hz⟩
        exact ⟨(z, x), hz, rfl⟩
    exact hKK ▸ isClosedMap_snd_of_compactSpace K hK
  let e := (hγ.isClosedEmbedding hi).isEmbedding.toHomeomorph
  let back : range κ → range γ := fun x => ⟨(x : ℂ)⁻¹ + p, by
    obtain ⟨r, hr⟩ := x.2
    refine ⟨circleParam r, ?_⟩
    rw [← hr]
    simp [κ]⟩
  have hback : Continuous back :=
    ((continuous_subtype_val.inv₀ (fun x : range κ => by
      obtain ⟨r, hr⟩ := x.2
      exact hr ▸ hκ₀ r)).add continuous_const).subtype_mk _
  let b : range κ → Circle := e.symm ∘ back
  have hb : Continuous b := e.symm.continuous.comp hback
  have hbr (r : ℝ) (x : range κ) (hx : κ r = (x : ℂ)) : b x = circleParam r := by
    apply e.injective
    change e (e.symm (back x)) = _
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change (x : ℂ)⁻¹ + p = γ (circleParam r)
    rw [← hx]
    simp [κ]
  have hbn (x : range κ) : b x ≠ -1 := by
    obtain ⟨r, hr⟩ := x.2
    rw [hbr r x hr]
    exact circleParam_ne r
  let a : range κ → ℝ := fun x => (b x : ℂ).arg / 2
  have ha : Continuous a := by
    have hc : Continuous (fun x : range κ => (b x : ℂ)) := continuous_subtype_val.comp hb
    have harg : Continuous (fun x => (b x : ℂ).arg) :=
      continuous_iff_continuousAt.mpr fun x =>
        ContinuousAt.comp' (f := fun y : range κ => (b y : ℂ)) (x := x)
          (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.mpr
            ⟨(circle_arg_lt (hbn x)).ne, (b x).coe_ne_zero⟩)) hc.continuousAt
    exact harg.div_const _
  have ha_mem (x : range κ) : a x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    exact ⟨by dsimp [a]; linarith [Complex.neg_pi_lt_arg (b x : ℂ)],
      by dsimp [a]; linarith [circle_arg_lt (hbn x)]⟩
  let aInv : C(range κ, ℝ) := ⟨Real.tan ∘ a, Real.continuousOn_tan_Ioo.comp_continuous ha ha_mem⟩
  obtain ⟨F, hF⟩ := aInv.exists_restrict_eq hclosed
  have hF' (r : ℝ) : F (κ r) = r := by
    let x : range κ := ⟨κ r, mem_range_self r⟩
    have hh : F (κ r) = Real.tan ((b x : ℂ).arg / 2) := DFunLike.congr_fun hF x
    rw [hh, hbr r x rfl, circleParam_arg, show 2 * Real.arctan r / 2 = Real.arctan r by ring,
      Real.tan_arctan]
  let T : ℂ → ℂ := fun x => (x - p)⁻¹
  let J := T '' (range γ)ᶜ
  have hJ : IsPreconnected J := hp.image T
    ((continuous_id.sub continuous_const).continuousOn.inv₀
      (fun x hx => sub_ne_zero.mpr (fun h => hx ⟨-1, h.symm⟩)))
  have hJ' : J = (range κ)ᶜ ∩ ({0}ᶜ : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwp : w - p ≠ 0 := sub_ne_zero.mpr (fun he => hw ⟨-1, he.symm⟩)
      refine ⟨?_, inv_ne_zero hwp⟩
      rintro ⟨r, hr⟩
      have ee : (γ (circleParam r) - p)⁻¹ = (w - p)⁻¹ := hr
      exact hw ⟨circleParam r, sub_left_injective (inv_injective ee)⟩
    · rintro ⟨hx, hx₀⟩
      have hn : x ≠ 0 := hx₀
      refine ⟨x⁻¹ + p, ?_, by simp [T]⟩
      rintro ⟨z, hz⟩
      apply hx
      apply (hrange x).mpr
      refine ⟨z, ?_⟩
      rw [hz, add_sub_cancel_right, inv_mul_cancel₀ hn]
  have hJsub : (range κ)ᶜ ⊆ closure J := by
    rw [hJ']
    exact (dense_compl_singleton (0 : ℂ)).open_subset_closure_inter hclosed.isOpen_compl
  exact closed_line_separates κ hκ F hF' hzero
    (hJ.subset_closure (hJ' ▸ inter_subset_left) hJsub)

private theorem far_preconnected (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected {x : ℂ | R < ‖x‖} := by
  let f : ℝ × Circle → ℂ := fun p => (p.1 : ℂ) * (p.2 : ℂ)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hpre := (isPreconnected_Ioi (a := R)).prod
    (isPreconnected_univ (α := Circle))
  have heq : f '' (Ioi R ×ˢ (univ : Set Circle)) = {x : ℂ | R < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨r, z⟩, ⟨hr, _⟩, rfl⟩
      have hr' : R < r := hr
      simpa [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR.trans_lt hr'), Circle.norm_coe]
        using hr'
    · intro hx
      have hx' : R < ‖x‖ := hx
      have hn : 0 < ‖x‖ := hR.trans_lt hx'
      have hn' : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
      let u : Circle := ⟨x / (‖x‖ : ℂ), by
        simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere,
          dist_zero_right]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne']⟩
      refine ⟨(‖x‖, u), ⟨hx', mem_univ u⟩, ?_⟩
      change (‖x‖ : ℂ) * (x / (‖x‖ : ℂ)) = x
      rw [mul_comm, div_mul_cancel₀ _ hn']
  exact heq ▸ hpre.image f hf.continuousOn

private theorem bounded_component_exists (γ : Circle → ℂ) (hγ : Continuous γ) (hi : Injective γ) :
    ∃ x ∈ (range γ)ᶜ, Bornology.IsBounded (connectedComponentIn (range γ)ᶜ x) := by
  by_contra! hno
  apply circle_separates γ hγ hi
  obtain ⟨R, hR, hnorm⟩ := (isCompact_range hγ).isBounded.exists_pos_norm_le
  let V : Set ℂ := {x : ℂ | R < ‖x‖}
  have hV : V ⊆ (range γ)ᶜ := fun x hx hx' => (not_lt_of_ge (hnorm x hx')) hx
  let a : ℂ := ((R + 1 : ℝ) : ℂ)
  have ha : a ∈ V := by
    change R < ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact lt_add_one R
  have hsub : (range γ)ᶜ ⊆ connectedComponentIn (range γ)ᶜ a := by
    intro x hx
    obtain ⟨y, hxy, hy⟩ : ∃ y ∈ connectedComponentIn (range γ)ᶜ x, R < ‖y‖ := by
      by_contra! hb
      exact hno x hx (isBounded_iff_forall_norm_le.mpr ⟨R, hb⟩)
    have hay := (far_preconnected R hR.le).subset_connectedComponentIn ha hV hy
    rw [(connectedComponentIn_eq hay).trans (connectedComponentIn_eq hxy).symm]
    exact mem_connectedComponentIn hx
  rw [hsub.antisymm (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

private theorem interval_dist_left {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) :
    dist a b ≤ dist a c := by
  change |(a : ℝ) - (b : ℝ)| ≤ |(a : ℝ) - (c : ℝ)|
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have hbc' : (b : ℝ) ≤ (c : ℝ) := hbc
  rw [abs_of_nonpos (sub_nonpos.mpr hab'), abs_of_nonpos (sub_nonpos.mpr (hab'.trans hbc'))]
  linarith

private theorem interval_dist_right {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) :
    dist b c ≤ dist a c := by
  change |(b : ℝ) - (c : ℝ)| ≤ |(a : ℝ) - (c : ℝ)|
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have hbc' : (b : ℝ) ≤ (c : ℝ) := hbc
  rw [abs_of_nonpos (sub_nonpos.mpr hbc'), abs_of_nonpos (sub_nonpos.mpr (hab'.trans hbc'))]
  linarith

private theorem short_step {a b : unitInterval} (h : a < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : unitInterval, a < c ∧ c < b ∧ dist a c < δ := by
  let e : ℝ := min (((b : ℝ) - (a : ℝ)) / 2) (δ / 2)
  have he : 0 < e := lt_min (half_pos (sub_pos.mpr h)) (half_pos hδ)
  have hea : (a : ℝ) + e < (b : ℝ) := by
    have hab : (a : ℝ) < (b : ℝ) := h
    have := min_le_left (((b : ℝ) - (a : ℝ)) / 2) (δ / 2)
    dsimp [e]
    linarith
  have hed : e < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let c : unitInterval := ⟨(a : ℝ) + e, ⟨by linarith [a.2.1], hea.le.trans b.2.2⟩⟩
  refine ⟨c, ?_, hea, ?_⟩
  · change (a : ℝ) < (a : ℝ) + e
    linarith
  · change |(a : ℝ) - ((a : ℝ) + e)| < δ
    rwa [show (a : ℝ) - ((a : ℝ) + e) = -e by ring, abs_neg, abs_of_pos he]

/-- Extend a partial section by traversing a path during a short initial interval. -/
private theorem section_of_open_graph {X : Type*} [TopologicalSpace X]
    (U : unitInterval → Set X) (ho : IsOpen {p : unitInterval × X | p.2 ∈ U p.1})
    (hp : ∀ t, IsPathConnected (U t)) :
    ∃ f : unitInterval → X, Continuous f ∧ ∀ t, f t ∈ U t := by
  classical
  let S : Set unitInterval := {t | ∃ f : unitInterval → X, Continuous f ∧
    ∀ u, u ≤ t → f u ∈ U u}
  have hzero : (0 : unitInterval) ∈ S := by
    obtain ⟨y, hy⟩ := (hp 0).nonempty
    refine ⟨fun _ => y, continuous_const, fun u hu => ?_⟩
    have : u = 0 := le_antisymm hu u.2.1
    simpa [this] using hy
  have hlocal {t : unitInterval} {y : X} (hy : y ∈ U t) :
      ∃ ε > 0, ∀ u ∈ ball t ε, y ∈ U u := by
    have h : IsOpen ((fun u : unitInterval => (u, y)) ⁻¹'
        {p : unitInterval × X | p.2 ∈ U p.1}) := ho.preimage (by fun_prop)
    exact Metric.mem_nhds_iff.mp (h.mem_nhds hy)
  have hOpen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    obtain ⟨f, hf, hm⟩ := ht
    obtain ⟨ε, hε, hstay⟩ := hlocal (hm t le_rfl)
    refine Metric.mem_nhds_iff.mpr ⟨ε, hε, fun r hr => ?_⟩
    refine ⟨fun u => f (min t u), hf.comp (continuous_const.min continuous_id), fun u hu => ?_⟩
    by_cases hut : u ≤ t
    · simpa only [min_eq_right hut] using hm u hut
    · have htu := le_of_not_ge hut
      change f (min t u) ∈ U u
      rw [min_eq_left htu]
      apply hstay u
      rw [mem_ball, dist_comm u t]
      exact (interval_dist_left htu hu).trans_lt (by simpa [mem_ball, dist_comm r t] using hr)
  have hClosed : IsClosed S := by
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨y, hy⟩ := (hp t).nonempty
    obtain ⟨ε, hε, hstay⟩ := hlocal hy
    obtain ⟨r, hr, hrs⟩ := mem_closure_iff_nhds.mp ht _ (ball_mem_nhds t hε)
    obtain ⟨f, hf, hm⟩ := hrs
    by_cases htr : t ≤ r
    · exact ⟨f, hf, fun u hu => hm u (hu.trans htr)⟩
    have hrt : r < t := lt_of_not_ge htr
    obtain ⟨p, hpath⟩ := (hp r).joinedIn (f r) (hm r le_rfl) y (hstay r hr)
    obtain ⟨V, W, hV, _, hrV, hPW, hVW⟩ := generalized_tube_lemma
      (isCompact_singleton (x := r)) (isCompact_range p.continuous) ho
      (by
        rintro ⟨u, z⟩ ⟨hu, ⟨v, rfl⟩⟩
        have : u = r := mem_singleton_iff.mp hu
        subst u
        exact hpath v)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hrV (mem_singleton r)))
    obtain ⟨v, hrv, hvt, hdist⟩ := short_step hrt hδ
    have hden : 0 < (v : ℝ) - (r : ℝ) := sub_pos.mpr hrv
    let q : unitInterval → X := fun u => p (projIcc 0 1 zero_le_one
      (((u : ℝ) - (r : ℝ)) / ((v : ℝ) - (r : ℝ))))
    have hq : Continuous q := p.continuous.comp <| continuous_projIcc.comp (by fun_prop)
    have hqr : q r = f r := by simp [q]
    refine ⟨(Iic r).piecewise f q, hf.piecewise (fun u hu => ?_) hq, fun u hu => ?_⟩
    · have : u = r := mem_singleton_iff.mp (frontier_Iic_subset r hu)
      simpa [this] using hqr.symm
    by_cases hur : u ≤ r
    · rw [piecewise_eq_of_mem (Iic r) f q hur]
      exact hm u hur
    rw [piecewise_eq_of_notMem (Iic r) f q hur]
    by_cases huv : u ≤ v
    · have huV : u ∈ V := hball (by
        rw [mem_ball, dist_comm u r]
        exact (interval_dist_left (le_of_not_ge hur) huv).trans_lt hdist)
      have hquW : q u ∈ W := hPW ⟨_, rfl⟩
      exact hVW (show (u, q u) ∈ V ×ˢ W from ⟨huV, hquW⟩)
    · have hvu : (v : ℝ) ≤ (u : ℝ) := le_of_not_ge huv
      have hratio : 1 ≤ ((u : ℝ) - (r : ℝ)) / ((v : ℝ) - (r : ℝ)) :=
        (le_div_iff₀ hden).mpr (by simpa using sub_le_sub_right hvu (r : ℝ))
      have hqu : q u = y := by
        change p (projIcc 0 1 zero_le_one _) = y
        rw [projIcc_of_right_le zero_le_one hratio]
        exact p.target
      rw [hqu]
      apply hstay u
      rw [mem_ball]
      exact (interval_dist_right (le_of_not_ge hur) hu).trans_lt hr
  have hAll : S = univ := (isClopen_iff.mp ⟨hClosed, hOpen⟩).resolve_left
    (fun he => by simp [he] at hzero)
  obtain ⟨f, hf, hm⟩ : (1 : unitInterval) ∈ S := by rw [hAll]; trivial
  exact ⟨f, hf, fun t => hm t t.2.2⟩

private theorem complex_selection (L : unitInterval → Circle → ℂ) (hi : ∀ t, Injective (L t))
    (hL : Continuous (fun p : unitInterval × Circle => L p.1 p.2)) :
    ∃ f : unitInterval → ℂ, Continuous f ∧ ∀ t, f t ∈ (range (L t))ᶜ ∧
      Bornology.IsBounded (connectedComponentIn (range (L t))ᶜ (f t)) := by
  let U : unitInterval → Set ℂ := fun t => {x | x ∈ (range (L t))ᶜ ∧
    Bornology.IsBounded (connectedComponentIn (range (L t))ᶜ x)}
  have hslice (t : unitInterval) : Continuous (L t) :=
    hL.comp (by fun_prop : Continuous (fun z : Circle => (t, z)))
  have hopen : IsOpen {p : unitInterval × ℂ | p.2 ∈ U p.1} := by
    let F : (unitInterval × ℂ) × Circle → ℂ := fun p => L p.1.1 p.2 - p.1.2
    have hp : Continuous (fun p : (unitInterval × ℂ) × Circle => (p.1.1, p.2)) := by fun_prop
    have hx : Continuous (fun p : (unitInterval × ℂ) × Circle => p.1.2) := by fun_prop
    have hF : Continuous F := (hL.comp hp).sub hx
    convert isOpen_log_status hF False using 1
    ext ⟨t, x⟩
    change (x ∈ (range (L t))ᶜ ∧ Bornology.IsBounded
      (connectedComponentIn (range (L t))ᶜ x)) ↔
      (∀ z, L t z - x ≠ 0) ∧ (HasLog (fun z => L t z - x) ↔ False)
    have hn : (∀ z, L t z - x ≠ 0) ↔ x ∈ (range (L t))ᶜ := by
      simp [sub_ne_zero, mem_range]
    rw [hn, iff_false]
    exact and_congr_right (bounded_iff_no_log (hslice t) (hi t))
  have hpath (t : unitInterval) : IsPathConnected (U t) := by
    obtain ⟨x, hx, hxb⟩ := bounded_component_exists (L t) (hslice t) (hi t)
    have he : U t = connectedComponentIn (range (L t))ᶜ x := by
      ext y
      constructor
      · rintro ⟨hy, hyb⟩
        rw [bounded_components_eq (hslice t) (hi t) hx hy hxb hyb]
        exact mem_connectedComponentIn hy
      · intro hy
        exact ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy) ▸ hxb⟩
    rw [he]
    have ho : IsOpen (connectedComponentIn (range (L t))ᶜ x) :=
      (isCompact_range (hslice t)).isClosed.isOpen_compl.connectedComponentIn
    exact ho.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)
  exact section_of_open_graph U hopen hpath

end OMA.Mo247198

theorem OMA.solution : type_of% @OMA.S_mo_247198.main := by
  intro L hi hL
  let e := Complex.orthonormalBasisOneI.repr
  let Γ : unitInterval → Circle → ℂ := fun t z => e.symm (L t z)
  have hΓi (t : unitInterval) : Injective (Γ t) := e.symm.injective.comp (hi t)
  have hΓ : Continuous (fun p : unitInterval × Circle => Γ p.1 p.2) :=
    e.symm.continuous.comp hL
  obtain ⟨f, hf, hmem⟩ := OMA.Mo247198.complex_selection Γ hΓi hΓ
  refine ⟨fun t => e (f t), e.continuous.comp hf, fun t => ?_⟩
  obtain ⟨ht, hb⟩ := hmem t
  have he : e '' (range (Γ t))ᶜ = (range (L t))ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨z, hz⟩
      exact hy ⟨z, by change e.symm (L t z) = y; rw [hz, e.symm_apply_apply]⟩
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      rintro ⟨z, hz⟩
      apply hx
      exact ⟨z, e.symm.injective hz⟩
  have him := e.toHomeomorph.image_connectedComponentIn ht
  change e '' connectedComponentIn (range (Γ t))ᶜ (f t) =
    connectedComponentIn (e '' (range (Γ t))ᶜ) (e (f t)) at him
  rw [he] at him
  exact ⟨he ▸ mem_image_of_mem e ht, him ▸ e.isometry.lipschitz.isBounded_image hb⟩
